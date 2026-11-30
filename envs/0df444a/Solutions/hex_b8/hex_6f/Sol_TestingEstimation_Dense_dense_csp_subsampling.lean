-- Prove2me | solution 1 for TestingEstimation.Dense.dense_csp_subsampling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:50:01.261834+00:00
-- url     : https://prove2.me/submissions/67b9c4fb-3500-49dc-b1d4-dc2cb2d9b76c

import Theorems.hex_5e.hex_7d.Thm_TestingEstimation_Dense_FF_iid_upper
import Theorems.hex_12.hex_55.Thm_TestingEstimation_Dense_FF_transfer
import Theorems.hex_c5.hex_40.Thm_TestingEstimation_Dense_FF_parameters

open TestingEstimation.Dense

theorem solution :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (k : ℕ), 0 < k → ∀ (A : Type) [Fintype A] [Nonempty A],
      ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ n : ℕ, ∀ I : DenseCSP n k A,
      PayoffsIn01 I →
      let Q : ℝ := Fintype.card A
      let m : ℕ := ⌈c * (k:ℝ)^12 * (θ^6)⁻¹ * (logTwo (Q*(k:ℝ)^2/θ))^2⌉₊
      c^2 * (k:ℝ)^24 * (θ^13)⁻¹ * (logTwo (Q*(k:ℝ)^2/θ))^4 ≤ (n:ℝ) →
      m ≤ n →
      |sampleValue I m - optimum I| ≤ C*θ ∧
      (∀ U : Finset (Fin n),
        IsGreatest (Set.range (cspScore I U)) (cspValue I U)) := by
  obtain ⟨c, hc1, hpar⟩ := TestingEstimation.Dense.FF.parameters
  refine ⟨c, 14, by linarith, by norm_num, ?_⟩
  intro k hk A _ _ θ hθ hθ1 n I hI Q m hn hmn
  have hQ1 : (1:ℝ) ≤ Q := by
    simp only [Q]; exact_mod_cast Fintype.card_pos
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hL : 0 < logTwo (Q*(k:ℝ)^2/θ) := by
    unfold logTwo
    apply div_pos _ (Real.log_pos (by norm_num))
    apply Real.log_pos
    rw [lt_div_iff₀ hθ]
    nlinarith [one_le_pow₀ (n := 2) hk1]
  have hm1 : 1 ≤ m := by
    simp only [m]
    rw [Nat.one_le_ceil_iff]
    have : 0 < (θ^6)⁻¹ := by positivity
    have : (0:ℝ) < (k:ℝ)^12 := by positivity
    positivity
  have htr := TestingEstimation.Dense.FF.transfer I hI m hm1 hmn
  refine ⟨?_, htr.1⟩
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have hk' : k = 1 := by omega
    rw [htr.2.2.2.2 hk', sub_self, abs_zero]
    positivity
  · obtain ⟨T, σ, hT2, hTN, hσ, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      hpar k hk2 (Fintype.card A) Fintype.card_pos θ hθ hθ1
    obtain ⟨ψ, hψ⟩ := htr.2.2.2.1
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hup := TestingEstimation.Dense.FF.iid_upper (X := Fin n) (A := A) k m T σ
      (by omega) hT2 hTN hσ
      (fun v ζ => if h : Function.Injective v then I.payoff ⟨v, h⟩ ζ else 0)
      (by
        intro v ζ
        by_cases h : Function.Injective v
        · simp only [h, dite_true]; exact hI _ _
        · simp only [h, dite_false]; exact ⟨le_refl _, zero_le_one⟩)
      (by intro v ζ h; simp only [h, dite_false])
      (optimum I) htr.2.1 ψ (θ / k) θ (by positivity) hθ
    have hlow := htr.2.2.1
    have hnn : c ^ 2 * (k:ℝ) ^ 24 * (θ ^ 13)⁻¹ * (logTwo ((Fintype.card A : ℝ) * (k:ℝ) ^ 2 / θ)) ^ 4
        ≤ (n:ℝ) := hn
    have h9 := h8 n hnn
    have hkm : (k:ℝ)^2 / m ≤ θ := h7
    rw [abs_le] at hψ ⊢
    constructor
    · nlinarith
    · nlinarith
