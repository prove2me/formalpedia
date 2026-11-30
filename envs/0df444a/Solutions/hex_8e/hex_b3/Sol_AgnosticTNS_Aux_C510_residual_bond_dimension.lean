-- Prove2me | solution 1 for AgnosticTNS.Aux.C510.residual_bond_dimension
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:18:42.595768+00:00
-- url     : https://prove2.me/submissions/310c975b-3d1e-4518-abce-dbd8e12fb1e0

import Mathlib
import Theorems.hex_6f.hex_d7.Thm_AgnosticTNS_Aux_C59_agnostic_contraction_params

namespace AgnosticTNS.Aux.C510pf

/-- `d ^ max 1 (clog d ⌈X⌉₊) ≤ d * X` for `X ≥ 1`. -/
lemma pow_p_le (d : ℕ) (hd : 2 ≤ d) (X : ℝ) (hX : 1 ≤ X) :
    ((d ^ max 1 (Nat.clog d ⌈X⌉₊) : ℕ) : ℝ) ≤ d * X := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rcases Nat.eq_zero_or_pos (Nat.clog d ⌈X⌉₊) with h | h
  · rw [h]; simp; nlinarith
  · rw [max_eq_right h]
    have hc : 1 < ⌈X⌉₊ := by
      by_contra hc
      push Not at hc
      have : Nat.clog d ⌈X⌉₊ = 0 := Nat.clog_of_right_le_one hc d
      omega
    have h1 := Nat.pow_pred_clog_lt_self (by omega : 1 < d) hc
    have h2 : ((d ^ (Nat.clog d ⌈X⌉₊).pred : ℕ) : ℝ) < X := by
      have : d ^ (Nat.clog d ⌈X⌉₊).pred + 1 ≤ ⌈X⌉₊ := h1
      have h3 : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
      have : ((d ^ (Nat.clog d ⌈X⌉₊).pred : ℕ) : ℝ) + 1 ≤ ⌈X⌉₊ := by exact_mod_cast this
      linarith
    have e : d ^ Nat.clog d ⌈X⌉₊ = d * d ^ (Nat.clog d ⌈X⌉₊).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel h]
    rw [e]; push_cast
    push_cast at h2
    exact (mul_le_mul_of_nonneg_left h2.le hd0.le)

end AgnosticTNS.Aux.C510pf

open AgnosticTNS AgnosticTNS.Supplement AgnosticTNS.Aux.C510pf in
theorem solution {n : ℕ} (d χ : ℕ) (hd : 2 ≤ d) (hχ : 1 ≤ χ) (G : SimpleGraph (Fin n))
    (hG : G.Connected) (hn : 2 ≤ n) (steps : List (Finset (Fin n) × Finset (Fin n)))
    (hs : IsContractionSeq G steps) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ Ls : LearningSequence n, Ls.L = n - 1 ∧ ∀ i,
      ((d ^ pP d G χ Ls ε ε i : ℕ) : ℝ) ≤
        2048 * (d : ℝ) * (n : ℝ) ^ 2 * (χ : ℝ) ^ contrComplexity G steps / ε ^ 2 := by
  obtain ⟨Ls, hL, hb⟩ := AgnosticTNS.Aux.C59.agnostic_contraction_params d χ hd hχ G hG hn steps hs
    ε ε hε hε
  refine ⟨Ls, hL, fun i => ?_⟩
  obtain ⟨-, hp, -⟩ := hb i
  rw [min_self] at hp
  set C := contrComplexity G steps
  set X : ℝ := 2048 * (n : ℝ) ^ 2 * ((χ ^ C : ℕ) : ℝ) / ε ^ 2 with hX
  have hχC : (1 : ℝ) ≤ ((χ ^ C : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hχ
  have hX1 : 1 ≤ X := by
    rw [hX, le_div_iff₀ (by positivity)]
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hpow := pow_p_le d hd X hX1
  calc ((d ^ pP d G χ Ls ε ε i : ℕ) : ℝ) ≤ ((d ^ max 1 (Nat.clog d ⌈X⌉₊) : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by omega) hp
    _ ≤ d * X := hpow
    _ = 2048 * (d : ℝ) * (n : ℝ) ^ 2 * (χ : ℝ) ^ C / ε ^ 2 := by
        rw [hX]; push_cast; ring
