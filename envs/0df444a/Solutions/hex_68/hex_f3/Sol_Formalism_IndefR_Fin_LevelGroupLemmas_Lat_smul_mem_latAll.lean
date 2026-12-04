-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.Lat.smul_mem_latAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:55:45.380169+00:00
-- url     : https://prove2.me/submissions/dffcb7b0-0cf0-459c-a664-0906aea4eaf3

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Theorems.hex_31.hex_83.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_finPart_lift
import Theorems.hex_84.hex_8d.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_eq_lift_of_infPart
import Theorems.hex_39.hex_3a.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_lift_mul
import Theorems.hex_fa.hex_5b.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_mul_lift
import Theorems.hex_dd.hex_2d.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_latAll_infPart
import Theorems.hex_3a.hex_0b.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_lift_smul_mem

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
theorem _root_.solution {a : AE D} (ha : finPart D a ∈ intAE D) {u : WO S T} (hu : u ∈ latAll S T ΛS ΛT) :
    a • u ∈ latAll S T ΛS ΛT := by
  have e : a • u = lift (finPart D a) • u := by
    ext i j
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      eq_lift_of_infPart (u i j) (latAll_infPart hu i j), mul_lift, lift_mul, finPart_lift]
  rw [e]; exact lift_smul_mem ha hu
end Formalism.IndefR.Fin.LevelGroupLemmas.Lat
