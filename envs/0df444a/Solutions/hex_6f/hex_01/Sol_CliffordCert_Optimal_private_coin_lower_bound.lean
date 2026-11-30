-- Prove2me | solution 1 for CliffordCert.Optimal.private_coin_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:43:25.180012+00:00
-- url     : https://prove2.me/submissions/640a346c-eac2-46f4-af88-2c333d72fa4d

import Theorems.hex_81.hex_43.Thm_CliffordCert_Optimal_LB_pd_protocol_lower_bound
import Theorems.hex_1d.hex_05.Thm_CliffordCert_Optimal_LB_depolarized_protocol
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix ComplexOrder
open CliffordCert.Optimal
lemma mm_state (n : ℕ) : IsState (maximallyMixed n) := by
  unfold IsState WildeQIT.IsDensityOperator maximallyMixed
  constructor
  · apply Matrix.PosSemidef.smul Matrix.PosSemidef.one
    have : (0 : ℂ) ≤ (2 : ℂ) ^ n := by
      have : ((2 : ℝ) ^ n : ℂ) = (2 : ℂ) ^ n := by push_cast; ring
      rw [← this]; exact_mod_cast (by positivity : (0 : ℝ) ≤ 2 ^ n)
    exact inv_nonneg.mpr this
  · rw [Matrix.trace_smul, Matrix.trace_one]
    simp [Fintype.card_fun, Fintype.card_fin]
theorem solution :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ (n q : ℕ), 1 ≤ q → q ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ m : ℕ, FeasibleBudget (Bits n) (Bits q) ε m →
        c * (2 : ℝ)^(3*n) / ((2 : ℝ)^(2*q) * ε^2) ≤ (m : ℝ) := by
  refine ⟨1 / 100000, 1 / 400, by norm_num, by norm_num, by norm_num, ?_⟩
  intro n q hq hqn ε hε hε0 m hfeas
  by_contra hlt
  push Not at hlt
  have hσ := mm_state n
  obtain ⟨P, hcert1, hcert2⟩ := hfeas _ hσ
  set η : ℝ := 1 / (100 * ((m : ℝ) + 1)) with hη
  have hηpos : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]; nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hmη : (m : ℝ) * η ≤ 1 / 100 := by
    rw [hη, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  obtain ⟨P', -, hPD, hclose⟩ := LB.depolarized_protocol P η hηpos hη1
  obtain ⟨ρ, hρ, hfar, hacc⟩ := LB.pd_protocol_lower_bound n q hq hqn ε hε hε0 m P'
    (fun j => hPD j _ hσ) hlt
  have h1 := hcert2 ρ hρ hfar
  have h2 := abs_le.mp (hclose _ hσ)
  have h3 := abs_le.mp (hclose _ hρ)
  linarith [h2.1, h2.2, h3.1, h3.2]
