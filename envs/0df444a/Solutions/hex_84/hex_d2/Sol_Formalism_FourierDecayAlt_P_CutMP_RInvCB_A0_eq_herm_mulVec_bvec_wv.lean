-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.RInvCB.A0_eq_herm_mulVec_bvec_wv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:03:50.011705+00:00
-- url     : https://prove2.me/submissions/d84ee6fc-13ff-4d67-a898-ecc65ec5b851

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_89.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_DetTransposeApply
import Definitions.hex_eb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvCB
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Matrix
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.RInvCB
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.RInvCB
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (g : Q.Mx k r) (p : Fin (2 * r + k + 1)) :
    A0 k r z g p = fun q => herm (Hpk k r) (g *ᵥ bvec q) (wv k r z p) := by
  funext q; unfold A0 wv; split_ifs <;> rfl
end Formalism.FourierDecayAlt.P.CutMP.RInvCB
