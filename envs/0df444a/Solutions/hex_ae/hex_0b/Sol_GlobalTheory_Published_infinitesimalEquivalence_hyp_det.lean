-- Prove2me | solution 1 for GlobalTheory.Published.infinitesimalEquivalence_hyp_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:45:56.336142+00:00
-- url     : https://prove2.me/submissions/0046fc54-6af8-420e-8d1f-fe63b5e679b8

import Mathlib
import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedType
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsKStableOnKFiniteVectors
import Definitions.hex_ae.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsAdmissibleSubOfFiniteDimensional
import Theorems.hex_f7.hex_14.Thm_GlobalTheory_GKModule_isGKHom_id
import Theorems.hex_cb.hex_0b.Thm_GlobalTheory_Published_det_isURepOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta Matrix
open GlobalTheory.SmoothGlob (lieSet)
open scoped ContDiff
open GlobalTheory GlobalTheory.Published
open GlobalTheory.GKModule
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.Published
theorem _root_.solution (ε : Fin n → Bool) :
    IsURepOn (UJset ε) (fun g => g.det • (1 : ℂ →L[ℂ] ℂ)) ∧ IsIrredOn (UJset ε) (fun g => g.det • (1 : ℂ →L[ℂ] ℂ)) ∧
      kFinVec ε (fun g => g.det • (1 : ℂ →L[ℂ] ℂ)) = ⊤ ∧
      IsGKHom ε (fun g => g.det • (1 : ℂ →L[ℂ] ℂ)) (fun g => g.det • (1 : ℂ →L[ℂ] ℂ))
        (LinearEquiv.refl ℂ _).toLinearMap :=
  ⟨(det_isURepOn ε).1, (det_isURepOn ε).2.1, eq_top_iff.2 fun v _ => (det_isURepOn ε).2.2 v, isGKHom_id _ _⟩
end GlobalTheory.Published
