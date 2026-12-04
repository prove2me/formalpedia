-- Prove2me | solution 2 for Formalism.IndefR.Fin.LevelGroupLemmas.Lat.heisO_add_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:29:08.766684+00:00
-- url     : https://prove2.me/submissions/eae7d252-3490-4af1-8d16-e77a60e7b0cf

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Theorems.hex_2c.hex_6e.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_symplOH_add_left
import Theorems.hex_4f.hex_bd.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_symplOH_add_right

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
variable (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E))
variable {S T ΛS ΛT}
namespace Formalism.IndefR.Fin.LevelGroupLemmas.Lat
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) {a b : WO S T} (hab : symplOH S T a b = 0)
    (f : WO S T → ℂ) : heisO ψ S T (a + b) f = heisO ψ S T a (heisO ψ S T b f) := by
  funext w
  unfold heisO
  rw [symplOH_add_right, symplOH_add_left, hab, add_zero, AddChar.map_add_eq_mul, add_assoc]
  ring
end Formalism.IndefR.Fin.LevelGroupLemmas.Lat
