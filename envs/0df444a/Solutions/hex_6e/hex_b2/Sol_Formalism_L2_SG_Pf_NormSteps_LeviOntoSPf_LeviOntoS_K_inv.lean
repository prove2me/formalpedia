-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviOntoS_K_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:38:46.223069+00:00
-- url     : https://prove2.me/submissions/9f2dcbd6-21ea-45b7-b287-be4cd82365bd

import Mathlib
import Definitions.hex_ae.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsB
import Definitions.hex_d1.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoS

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PoincareInHH.PoincareSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NormSteps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf
variable {D : D7}
variable {X : Formalism.L2.SG.HidaSetting.HidaSetting D} (TR : TypedRed X) (u : D.what₂.Word)
variable (X)
variable {X}
namespace Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf
theorem _root_.solution {κ : X.B.I.Gf} (hκ : κ ∈ X.B.I.Kset) : κ⁻¹ ∈ X.B.I.Kset := by
  exact Subgroup.inv_mem (Formalism.UG.stabGL X.B.I.Lf) hκ
end Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf
