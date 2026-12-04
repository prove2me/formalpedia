-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.WeylCellAction.smooth_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:42:29.610006+00:00
-- url     : https://prove2.me/submissions/33394557-4115-48b4-9a0f-84601ddec1a1

import Definitions.hex_f0.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinorCellOfParts
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_51.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightDerivativeRulePsi
import Definitions.hex_e0.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellMulVecBasis
import Theorems.hex_02.hex_96.Thm_Formalism_FourierDecayAlt_P_WeylCellAction_lmul_coe
import Theorems.hex_ec.hex_53.Thm_Formalism_FourierDecayAlt_P_WeylCellAction_cont_lmul
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WeylCellAction
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx3
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.WeylCellAction
theorem _root_.solution {i j : Fin (r + 1)} {D : Set (Mx k r)} {f : Mx k r → E} (M : Mx k r)
    (hM : ∀ x ∈ Glev k r i, M * x ∈ Glev k r j) (hf : SmoothLev k r j D f) :
    SmoothLev k r i {x | M * x ∈ D} (fun x => f (M * x)) := by
  intro x₀ hx₀
  obtain ⟨U, F, hU, hx₀U, hF, hFU⟩ := hf (M * x₀) ⟨hM x₀ hx₀.1, hx₀.2⟩
  have hc : Continuous fun x : Mx k r => M * x := cont_lmul M
  refine ⟨(fun x => M * x) ⁻¹' U, fun x => F (M * x), hU.preimage hc, hx₀U, ?_, ?_⟩
  · have hl : ContDiff ℝ ∞ fun x : Mx k r => M * x := by
      rw [← lmul_coe]; exact (lmul M).contDiff
    exact hF.comp hl.contDiffOn (fun x hx => hx)
  · intro g hg hgl
    exact hFU _ hg (hM g hgl)
end Formalism.FourierDecayAlt.P.WeylCellAction
