-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.Lat.eq_liftI_add_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:49:43.646157+00:00
-- url     : https://prove2.me/submissions/a8c7cd6d-299d-49e6-ba05-5f9a65279eb6

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Theorems.hex_98.hex_17.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_lift_tmul
import Theorems.hex_78.hex_87.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_liftI_tmul
import Theorems.hex_3a.hex_d1.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_liftI_add
import Theorems.hex_0a.hex_15.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_liftI_zero
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas Formalism.IndefR.Fin.LevelGroupLemmas.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin.LevelGroupLemmas.Lat
theorem _root_.solution (x : AE D) : x = liftI (infPart D x) + lift (finPart D x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, liftI_zero, lift_zero, add_zero]
  | add x y hx hy =>
    rw [map_add, map_add, liftI_add, lift_add]
    conv_lhs => rw [hx, hy]
    abel
  | tmul p w =>
    erw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
    rw [liftI_tmul, lift_tmul, ← TensorProduct.add_tmul]
    congr 1
    exact Prod.ext (add_zero _).symm (zero_add _).symm
end Formalism.IndefR.Fin.LevelGroupLemmas.Lat
