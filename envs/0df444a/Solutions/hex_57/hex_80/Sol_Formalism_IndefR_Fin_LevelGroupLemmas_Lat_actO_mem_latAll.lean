-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.Lat.actO_mem_latAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:38:51.20626+00:00
-- url     : https://prove2.me/submissions/f0714cf7-d1f8-42de-84e8-118f07f94e63

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Theorems.hex_b7.hex_c5.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_finE_coe
import Theorems.hex_97.hex_ed.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_genL_eq_genE
import Theorems.hex_2b.hex_5d.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_actO_genE
import Theorems.hex_e6.hex_11.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_genE_mem
import Theorems.hex_11.hex_dc.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_St_mulVec_mem
import Theorems.hex_a9.hex_20.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_mem_hatL_of_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
theorem _root_.solution {βS : GL (Fin S.rank) (EAf D)} {βT : GL (Fin T.rank) (EAf D)}
    (hfS : Formalism.L2.DIV.IsFrame βS ΛS) (hfT : Formalism.L2.DIV.IsFrame βT ΛT) {g : GA D S} {h : GA D T}
    (hg : Lev.finE S g ∈ Formalism.L2.DIV.St βS) (hh : Lev.finE T h ∈ Formalism.L2.DIV.St βT) {u : WO S T}
    (hu : u ∈ latAll S T ΛS ΛT) : actO S T g h u ∈ latAll S T ΛS ΛT := by
  induction hu using AddSubgroup.closure_induction with
  | mem w hw =>
    obtain ⟨α, hα, _, a, ha, s, hs, t, ht, rfl⟩ := hw
    have hmem : actO S T g h (genL S T α a s t) ∈ latAll S T ΛS ΛT := by
      rw [genL_eq_genE, actO_genE]
      refine genE_mem hα ha ?_ ?_
      · rw [← finE_coe]; exact St_mulVec_mem hfT hh (mem_hatL_of_mem ht)
      · rw [← finE_coe]; exact St_mulVec_mem hfS hg (mem_hatL_of_mem hs)
    exact hmem
  | zero => unfold actO; rw [Matrix.mul_zero, Matrix.zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => unfold actO at *; rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hx hy
  | neg x _ hx => unfold actO at *; rw [Matrix.mul_neg, Matrix.neg_mul]; exact neg_mem hx
end Formalism.IndefR.Fin.LevelGroupLemmas.Lat
