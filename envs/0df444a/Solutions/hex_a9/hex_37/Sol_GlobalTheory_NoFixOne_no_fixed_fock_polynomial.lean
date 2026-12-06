-- Prove2me | solution 1 for GlobalTheory.NoFixOne.no_fixed_fock_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:51:38.17895+00:00
-- url     : https://prove2.me/submissions/499afd68-d29e-4d29-b57f-2afe14203d98

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_73.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionVanishing
import Theorems.hex_65.hex_7b.Thm_GlobalTheory_NoFixOne_Yv_kc
import Theorems.hex_87.hex_0f.Thm_GlobalTheory_NoFixOne_Yv_trace
import Theorems.hex_32.hex_1d.Thm_GlobalTheory_NoFixOne_comp
import Theorems.hex_a0.hex_55.Thm_GlobalTheory_NoFixOne_exists_ker
import Theorems.hex_e4.hex_4f.Thm_GlobalTheory_NoFixOne_ext_kc
import Theorems.hex_9c.hex_04.Thm_GlobalTheory_NoFixOne_ode
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_NoFixOne_path_eval
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.NoFixOne
open MvPolynomial Formalism.BasicNotions.TH
theorem solution : ∀ (P Q R S : ℕ) (c : ℂ) (f : Formalism.BasicNotions.TH.Pol P Q R S), S < Q → c.re < ((R : ℝ) - S) / 2 →
    (∀ Y : Formalism.BasicNotions.TH.Mat P Q, Formalism.BasicNotions.TH.IsKC Y → Y ∈ Formalism.BasicNotions.TH.upq P Q →
      Formalism.BasicNotions.TH.fockAct1 P Q R S Y f + (c * Y.trace) • f = 0) → f = 0 := by
  intro P Q R S c f hSQ hc h
  apply MvPolynomial.funext
  intro pt
  obtain ⟨v, hv0, hv⟩ := exists_ker hSQ (fun a x => pt (Sum.inr a, Sum.inr x))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
  have hi' : v i ≠ 0 := hi
  set u : Fin Q → ℂ := Pi.single i (v i)⁻¹ with hu
  have huv : ∑ a, v a * u a = 1 := by
    rw [Finset.sum_eq_single i]
    · simp [hu, hi']
    · intro b _ hb; simp [hu, hb]
    · simp
  have hY := ext_kc c f h (Yv v u) (Yv_kc v u)
  rw [Yv_trace, huv, mul_one] at hY
  have hc' := comp pt v u f hv huv
  set w : Fin R → ℂ := fun x => ∑ b, u b * pt (Sum.inr b, Sum.inl x) with hw
  have h2 := congrArg (aeval (path pt v w)) hY
  rw [map_add, map_zero, hc', map_smul, Polynomial.smul_eq_C_mul] at h2
  have hψ : aeval (path pt v w) f = 0 := by
    apply ode _ ((((R : ℂ) - S) / 2) - c)
    · have : ((((R : ℂ) - S) / 2) - c).re = ((R : ℝ) - S) / 2 - c.re := by simp
      rw [this]; linarith
    · have e : Polynomial.C ((((R : ℂ) - S) / 2) - c) = -Polynomial.C (((S : ℂ) - R) / 2) - Polynomial.C c := by
        rw [← map_neg, ← map_sub]; congr 1; ring
      rw [e]; linear_combination -h2
  rw [← path_eval pt v w f, hψ]; simp
