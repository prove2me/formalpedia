-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LThBdd.stab_of_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:18:08.055607+00:00
-- url     : https://prove2.me/submissions/cadd34cb-8f66-4528-b076-21b019124d80

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_16.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AdelicConjTransposeBlockMatrixTwoByTwoFin_a0f6f0cb8c23f92f
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_42.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LThBddB
import Theorems.hex_47.hex_fb.Thm_PositivityTheory_Rg_Rsw_L_LThBdd_mulVec_mem_iff
import Theorems.hex_ba.hex_bb.Thm_GlobalTheory_AdelicU_matHom_proj
import Theorems.hex_38.hex_0a.Thm_GlobalTheory_AdelicU_mem_stabLoc
import Theorems.hex_a4.hex_9b.Thm_GlobalTheory_InertIwasawa_mulVec_mem_iff
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_f2.hex_c4.Thm_GlobalTheory_SW_TensVac_Good_proj
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LThBdd
variable {D : D7} {n : ℕ}
namespace PositivityTheory.Rg.Rsw.L.LThBdd
theorem _root_.solution {v : Pl D} (g : G D n) (hM : ∀ i j, cv D v (mat g i j) ∈ intLoc D.host.F D.host.E v)
    (hM' : ∀ i j, cv D v (mat g⁻¹ i j) ∈ intLoc D.host.F D.host.E v) :
    GlobalTheory.AdelicU.proj D.sp.cm.sig (Jst D n) v g ∈ stabLoc D.sp.cm.sig (Jst D n) (stdLattice D.host.E (n + n)) v := by
  have e : ∀ (h : G D n) i j, (GlobalTheory.AdelicU.matHom _ D.sp.cm.sig (Jst D n) (GlobalTheory.AdelicU.proj D.sp.cm.sig (Jst D n) v h)).1 i j =
      cv D v (mat h i j) := fun h i j => by rw [matHom_proj]; rfl
  rw [mem_stabLoc]
  intro y
  rw [mem_latLoc_stdLattice, mem_latLoc_stdLattice]
  refine mulVec_mem_iff _
    (M' := (GlobalTheory.AdelicU.matHom _ D.sp.cm.sig (Jst D n) (GlobalTheory.AdelicU.proj D.sp.cm.sig (Jst D n) v g⁻¹)).1)
    (fun i j => by rw [e]; exact hM i j) (fun i j => by rw [e]; exact hM' i j) ?_ y
  rw [← Units.val_mul, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, Units.val_one]
end PositivityTheory.Rg.Rsw.L.LThBdd
