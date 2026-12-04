-- Prove2me | solution 1 for Formalism.IndefR.Eqv.actO_inv_actO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:58:55.78756+00:00
-- url     : https://prove2.me/submissions/a0121e36-0da3-4658-ad0c-cfa3009a4637

import Definitions.hex_fa.hex_2e.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FuncSt
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_08.hex_5c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IsThetaFunOPull
import Theorems.hex_34.hex_fe.Thm_Formalism_IndefR_Eqv_actO_actO
import Theorems.hex_c0.hex_83.Thm_Formalism_IndefR_Eqv_actO_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open scoped TensorProduct ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Eqv
theorem _root_.solution (S T : HSp D) (g : GA D S) (h : GA D T) (x : WO S T) :
    actO S T g h (actO S T g⁻¹ h⁻¹ x) = x := by
  rw [actO_actO, mul_inv_cancel, mul_inv_cancel, actO_one]
end Formalism.IndefR.Eqv
