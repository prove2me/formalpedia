-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NormSteps.ColLatRepSPf.fmat_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:07:55.771682+00:00
-- url     : https://prove2.me/submissions/09a0fd5f-9a8c-4baa-af68-042fa14e92ea

import Mathlib
import Definitions.hex_ae.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsB
import Definitions.hex_63.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsColLatRepS
import Theorems.hex_14.hex_14.Thm_Formalism_L2_SG_Pf_NormSteps_ColLatRepSPf_fmat_mul
import Theorems.hex_3c.hex_36.Thm_Formalism_L2_SG_Pf_NormSteps_ColLatRepSPf_fmat_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NormSteps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NormSteps.ColLatRepSPf
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.Pf.NormSteps.ColLatRepSPf
theorem _root_.solution (a : X.B.I.Gf) : X.B.I.fmat a⁻¹ * X.B.I.fmat a = 1 := by
  rw [← fmat_mul, inv_mul_cancel, fmat_one]
end Formalism.L2.SG.Pf.NormSteps.ColLatRepSPf
