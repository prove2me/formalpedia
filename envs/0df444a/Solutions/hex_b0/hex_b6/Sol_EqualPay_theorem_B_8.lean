-- Prove2me | solution 1 for EqualPay.theorem_B_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:10:02.106628+00:00
-- url     : https://prove2.me/submissions/f1591ba4-3318-4ccd-b7cc-26104a87ca8f

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_29.hex_43.Def_EqualPay_RewardClasses
import Definitions.hex_50.hex_c4.Def_EqualPay_BEST
import Definitions.hex_fa.hex_b5.Def_EqualPay_QueryAlg

set_option autoImplicit false
open EqualPay

lemma sSup_eq_zero_of_forallB8 (s : Set ℝ) (h : ∀ v ∈ s, v = 0) : sSup s = 0 := by
  rcases s.eq_empty_or_nonempty with hs | ⟨v, hv⟩
  · simp [hs]
  · have : s = {0} := by
      ext x; constructor
      · intro hx; simp [h x hx]
      · intro hx; simp at hx; subst hx; simpa [h v hv] using hv
    simp [this]

theorem solution (φ : Objective) (hφ : φ.IsBEST) :
    ∀ d : ℕ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∃ n : ℕ,
      ∀ (A : QueryAlg n m) (σ : DemandRule m), σ.IsValid →
        (∀ I : Instance n m, I.IsValid → A.QueriesAtMost σ I ((n + m) ^ d)) →
        ∃ I : Instance n m, I.IsValid ∧ IsXOS I.f ∧
          expectedOut (queryRun A σ I ((n + m) ^ d + 1) []) (I.outValuePhi (φ.val I)) *
              ⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ ≤ 8 * I.OPTphiUnc (φ.val I) ∧
          expectedOut (queryRun A σ I ((n + m) ^ d + 1) []) (I.outValuePhi (φ.val I)) *
              ⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ ≤ 8 * I.OPTphiEq (φ.val I) := by
  intro d
  refine ⟨0, fun m _ => ⟨1, fun A σ _ _ => ?_⟩⟩
  let I : Instance 1 m := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩
  have hval : I.IsValid := ⟨⟨fun _ => le_rfl, fun _ _ _ => le_rfl, rfl⟩, fun _ => zero_le_one⟩
  have hsub : IsSubadditive I.f := fun _ _ => by simp [I]
  have hB := hφ 1 m I hval hsub
  have hφ0 : ∀ α, IsIRContract α → ∀ S, φ.val I α S = 0 := by
    intro α hα S
    have h1 := (hB.1 α hα S).1
    have h2 := (hB.1 α hα S).2
    simp only [Instance.principalUtil, I, mul_zero] at h1 h2
    linarith
  have hout : ∀ α, I.outValuePhi (φ.val I) α = 0 := by
    intro α
    unfold Instance.outValuePhi
    split_ifs with hα
    · apply sSup_eq_zero_of_forallB8
      rintro v ⟨S, -, rfl⟩
      exact hφ0 α hα S
    · rfl
  have hexp : ∀ μ : PMF (Option (Fin 1 → ℝ)), expectedOut μ (I.outValuePhi (φ.val I)) = 0 := by
    intro μ
    unfold expectedOut
    refine (tsum_congr fun o => ?_).trans tsum_zero
    cases o <;> simp [hout]
  have hunc : I.OPTphiUnc (φ.val I) = 0 := by
    unfold Instance.OPTphiUnc
    apply sSup_eq_zero_of_forallB8
    rintro v ⟨α, S, hα, -, rfl⟩
    exact hφ0 α hα S
  have heq : I.OPTphiEq (φ.val I) = 0 := by
    unfold Instance.OPTphiEq
    apply sSup_eq_zero_of_forallB8
    rintro v ⟨α, S, hα, -, -, rfl⟩
    exact hφ0 α hα S
  refine ⟨I, hval, ?_, ?_, ?_⟩
  · refine ⟨1, one_pos, fun _ _ => 0, fun _ _ => le_rfl, fun S => ?_⟩
    simp only [Finset.sum_const_zero, Finset.sup'_const]; rfl
  · rw [hexp, hunc]; simp
  · rw [hexp, heq]; simp
