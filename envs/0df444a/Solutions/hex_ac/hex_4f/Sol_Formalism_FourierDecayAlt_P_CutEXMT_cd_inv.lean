-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutEXMT.cd_inv
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:42:05.61668+00:00
-- url     : https://prove2.me/submissions/551fe07c-3cea-4e9a-9481-d4ce05cb9b77

import Definitions.hex_fd.hex_ad.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTA
import Definitions.hex_7e.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTB
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEXMT
open Formalism.FourierDecayAlt
variable {m : ℕ}
theorem _root_.solution (i j : Fin m) :
    ContDiffOn ℝ ∞ (fun M : Fin m → Fin m → ℂ => (Matrix.of M)⁻¹ i j) {M | (Matrix.of M).det ≠ 0}  := by
  have hc : ∀ l a : Fin m, ContDiff ℝ ∞ (fun Z : Fin m → Fin m → ℂ => Z l a) :=
    fun l a => (contDiff_apply ℝ ℂ a).comp (contDiff_apply ℝ _ l)
  have hdet : ∀ (F : (Fin m → Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ),
      (∀ a b, ContDiff ℝ ∞ fun M => F M a b) → ContDiff ℝ ∞ fun M => (F M).det := by
    intro F hF
    simp only [Matrix.det_apply']
    apply ContDiff.sum
    intro σ _
    apply ContDiff.mul contDiff_const
    exact contDiff_prod (fun i _ => hF _ _)
  have hD : ContDiff ℝ ∞ fun M : Fin m → Fin m → ℂ => (Matrix.of M).det := hdet (fun M => Matrix.of M) (fun a b => hc a b)
  have hA : ContDiff ℝ ∞ fun M : Fin m → Fin m → ℂ => (Matrix.of M).adjugate i j := by
    simp only [Matrix.adjugate_apply]
    apply hdet (fun M => (Matrix.of M).updateRow j (Pi.single i 1))
    intro a b
    by_cases h : a = j
    · subst h; simp only [Matrix.updateRow_self]; exact contDiff_const
    · simp only [Matrix.updateRow_ne h, Matrix.of_apply]; exact hc a b
  have h2 : ContDiffOn ℝ ∞ (fun M : Fin m → Fin m → ℂ => ((Matrix.of M).det)⁻¹ * (Matrix.of M).adjugate i j) {M | (Matrix.of M).det ≠ 0} :=
    (hD.contDiffOn.inv (fun M hM => hM)).mul hA.contDiffOn
  refine h2.congr ?_
  intro M hM
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
  rw [Ring.inverse_eq_inv']

