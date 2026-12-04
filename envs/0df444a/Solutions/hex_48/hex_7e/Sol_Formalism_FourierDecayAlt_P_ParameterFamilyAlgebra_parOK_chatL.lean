-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra.parOK_chatL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:36:55.301721+00:00
-- url     : https://prove2.me/submissions/153db863-6d4e-4766-ab91-27e176bb1ab5

import Definitions.hex_f7.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasDerivAtRightDerivativeCurve
import Definitions.hex_f6.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothGOfSf
import Theorems.hex_5d.hex_4d.Thm_Formalism_FourierDecayAlt_P_ParameterFamilyAlgebra_parOK_qminor
import Theorems.hex_0e.hex_3b.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_posL
import Theorems.hex_43.hex_08.Thm_Formalism_FourierDecayAlt_P_ParameterFamilyAlgebra_parOK_congr
import Theorems.hex_4c.hex_c8.Thm_Formalism_FourierDecayAlt_P_ParameterFamilyAlgebra_parOK_smulG
import Theorems.hex_d5.hex_5a.Thm_Formalism_FourierDecayAlt_P_ParameterFamilyAlgebra_parOK_sum
import Theorems.hex_ba.hex_85.Thm_Formalism_FourierDecayAlt_P_ParameterFamilyAlgebra_smoothG_const
import Theorems.hex_d8.hex_76.Thm_Formalism_FourierDecayAlt_P_ParameterFamilyAlgebra_smoothG_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra
theorem _root_.solution (u : ℂ) (a β : Mx k ρ → Fin (mdim k ρ (Fin.last ρ)) → ℂ)
    (ha : ∀ j, SmoothG k ρ (fun g => a g j)) (hβ : ∀ j, SmoothG k ρ (fun g => β g j)) :
    ParOK k ρ (E := E) (chatL (EH k ρ) (posL k ρ (Fin.last ρ)) u a β) := by
  refine parOK_congr (parOK_sum Finset.univ fun i' _ => parOK_sum Finset.univ fun j' _ =>
    parOK_smulG (smoothG_mul (smoothG_mul (smoothG_const _) (hβ i')) (ha j')) (parOK_qminor _ _ _))
    (fun f g => rfl)
end Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra
