-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_KeyFormula_exactField_hyps_bb4b3bd98d17
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:13:36.299847+00:00
-- url     : https://prove2.me/submissions/90e4d98e-d3d2-46d1-b672-2fad912a8a2e

import Mathlib
import Definitions.hex_67.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_ThetaKeyFormula_ZeroSetFinite
import Definitions.hex_a3.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_ThetaKeyFormula_ThetaThreeFamLinearIndependent
import Definitions.hex_5e.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_ThetaKeyFormula_RigSymFormTauIIsBasisOf
import Theorems.hex_46.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_rigSymFormTauI_isBasisOf_a1e28445b82a
import Theorems.hex_19.hex_58.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_formSec_X_zero_25b6e5472f1a
import Theorems.hex_4e.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_thetaThree_zero_finite_acc1125a749b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.KeyFormula
open Complex Matrix
noncomputable section
namespace GroundTheory.Heights₂.Heights.KeyFormula
theorem _root_.solution :
    rigSymFormTauI.g = 1 ∧ 3 ≤ 3 ∧ 1 ≤ 1 ∧ rigSymFormTauI.IsBasisOf 3 (r := 2) thetaThreeFam ∧
      (∀ i : Fin rigSymFormTauI.g,
        ((fun _ => MvPolynomial.X 0 : Fin rigSymFormTauI.g → MvPolynomial (Fin (2 + 1)) ℂ) i).IsHomogeneous 1) ∧
      rigSymFormTauI.ZeroSetFinite
        (fun i => rigSymFormTauI.formSec (r := 2) thetaThreeFam
          ((fun _ => MvPolynomial.X 0 : Fin rigSymFormTauI.g → MvPolynomial (Fin (2 + 1)) ℂ) i)) := by
  refine ⟨rfl, le_rfl, le_rfl, rigSymFormTauI_isBasisOf, fun _ => MvPolynomial.isHomogeneous_X _ _, ?_⟩
  obtain ⟨W, hW⟩ := thetaThree_zero_finite
  refine ⟨W.image (fun w => (fun _ => w : Fin 1 → ℂ)), fun z hz => ?_⟩
  have h0 : thetaThree 0 (z (0 : Fin 1)) = 0 := by
    have := hz (0 : Fin 1)
    simp only [formSec_X_zero] at this
    exact this
  obtain ⟨w', hw', m, k, hz0⟩ := hW (z (0 : Fin 1)) h0
  refine ⟨fun _ => w', Finset.mem_image.mpr ⟨w', hw', rfl⟩, fun _ => k, fun _ => m, ?_⟩
  funext i
  have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst hi
  show z (0 : Fin 1) = w' + (tauI.τ *ᵥ intVec (fun _ : Fin 1 => k)) 0 + ((m : ℤ) : ℂ)
  have hτ : (tauI.τ *ᵥ intVec (fun _ : Fin 1 => k)) 0 = (k : ℂ) * I := by
    simp [tauI, Matrix.mulVec, dotProduct, intVec, mul_comm]
  rw [hz0, hτ]
end GroundTheory.Heights₂.Heights.KeyFormula
