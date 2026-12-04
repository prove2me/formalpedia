-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.StepB.diff_qminor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:07:07.608484+00:00
-- url     : https://prove2.me/submissions/53a3b8e7-54d7-4458-9cff-646b6d1f4092

import Definitions.hex_1f.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepBRules
import Definitions.hex_e9.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialRaisingTopOfParts
import Definitions.hex_dd.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasDerivAtNormPow
import Definitions.hex_c8.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepB
import Theorems.hex_79.hex_ac.Thm_Formalism_FourierDecayAlt_P_CutMP_StepB_sm_qminor
import Theorems.hex_ec.hex_f1.Thm_Formalism_FourierDecayAlt_P_CutMP_StepB_cell_mem
import Theorems.hex_68.hex_41.Thm_Formalism_FourierDecayAlt_P_CutMP_StepB_cell_cd
import Theorems.hex_e7.hex_e0.Thm_Formalism_FourierDecayAlt_P_WeylCellAction_diff_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.StepB
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.Qx2 Formalism.FourierDecayAlt.P.PBN Formalism.FourierDecayAlt.P.PBN.MC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open scoped ContDiff
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set (Mx k r)} (hD : IsOpen D)
include hD
namespace Formalism.FourierDecayAlt.P.CutMP.StepB
theorem _root_.solution {f : Mx k r → E} (hf : SmoothLev k r 0 D f) {t : ℕ} (a b : Fin t → Fin (2 * r + k + 1)) (u : ℂ)
    {c : Fin r → ℂ} (hc : c ∈ OmX r) {g : Mx k r} (hg : g ∈ Glev k r (Fin.last r))
    (hcD : wCell k r (Fin.last r) c * g ∈ D) :
    DifferentiableAt ℝ (fun c' => qminorOp (EH k r) a b u f (wCell k r (Fin.last r) c' * g)) c :=
  Formalism.FourierDecayAlt.P.WeylCellAction.diff_comp (sm_qminor hD hf a b u) (φ := fun c' => wCell k r (Fin.last r) c' * g) cell_cd
    (fun c' hc' => cell_mem hc' hg) hc hcD
end Formalism.FourierDecayAlt.P.CutMP.StepB
