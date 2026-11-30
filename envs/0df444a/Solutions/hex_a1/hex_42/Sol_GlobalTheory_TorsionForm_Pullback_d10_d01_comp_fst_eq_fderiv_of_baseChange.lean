-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.d10_d01_comp_fst_eq_fderiv_of_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:34:42.970724+00:00
-- url     : https://prove2.me/submissions/bdffb86d-f5fd-4efc-b4f7-cd7b82fc26b6

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_9d.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10D01PullbackHolomorphic
import Theorems.hex_c1.hex_25.Thm_GlobalTheory_TorsionForm_Pullback_fderiv_baseChange_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
namespace GlobalTheory.TorsionForm.Pullback
theorem _root_.solution : ∀ {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E'] {g m : ℕ} (φ : E' → E) (F : Pt E g → Ext m) (G : Pt E g → ℂ) (P w : Pt E' g), DifferentiableAt ℂ φ P.1 → DifferentiableAt ℝ F (φ P.1, P.2) → DifferentiableAt ℝ G (φ P.1, P.2) → d10 (fun Q : Pt E' g => F (φ Q.1, Q.2)) P w = d10 F (φ P.1, P.2) (fderiv ℂ φ P.1 w.1, w.2) ∧ d01 (fun Q : Pt E' g => F (φ Q.1, Q.2)) P w = d01 F (φ P.1, P.2) (fderiv ℂ φ P.1 w.1, w.2) ∧ d10 (fun Q : Pt E' g => G (φ Q.1, Q.2)) P w = d10 G (φ P.1, P.2) (fderiv ℂ φ P.1 w.1, w.2) := by
  intro E E' _ _ _ _ g m φ F G P w hφ hF hG
  have hI : (Complex.I • w).1 = Complex.I • w.1 := rfl
  have key : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (H : Pt E g → W),
      DifferentiableAt ℝ H (φ P.1, P.2) → ∀ v : Pt E' g,
      fderiv ℝ (fun Q : Pt E' g => H (φ Q.1, Q.2)) P v = fderiv ℝ H (φ P.1, P.2) (fderiv ℂ φ P.1 v.1, v.2) :=
    fun H hH v => fderiv_baseChange_apply φ H P v hφ hH
  have hw : ((fderiv ℂ φ P.1 (Complex.I • w).1, (Complex.I • w).2) : Pt E g) =
      Complex.I • ((fderiv ℂ φ P.1 w.1, w.2) : Pt E g) := by
    simp [Prod.smul_mk, map_smul]
  refine ⟨?_, ?_, ?_⟩
  · simp only [d10, key F hF, hw]
  · simp only [d01, key F hF, hw]
  · simp only [d10, key G hG, hw]
end GlobalTheory.TorsionForm.Pullback
