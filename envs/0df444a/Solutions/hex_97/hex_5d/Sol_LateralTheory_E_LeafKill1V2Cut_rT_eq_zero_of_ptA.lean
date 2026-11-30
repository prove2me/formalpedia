-- Prove2me | solution 1 for LateralTheory.E.LeafKill1V2Cut.rT_eq_zero_of_ptA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:40:40.546775+00:00
-- url     : https://prove2.me/submissions/93b93d07-b2f1-4eca-adb9-61503eea202b

import Definitions.hex_17.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_LeafKill1Of
import Definitions.hex_c5.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_LeafKill2Of
import Definitions.hex_60.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_RTEqZeroOfPtA
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_d9.hex_75.Thm_LateralTheory_E_SecondDegreeKilling_Comp_rpl_comp
import Theorems.hex_1c.hex_53.Thm_LateralTheory_E_SecondDegreeKilling_Nbhd_rpl_congr
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafKill1V2Cut
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut
namespace LateralTheory.E.LeafKill1V2Cut
theorem _root_.solution (q : ℕ) (i : ℤ) {Y B W : Scheme.{0}} (p : Y ⟶ B) (ι : W ⟶ B) (U : B.Etale) {A : Type}
    [CommRing A] (t : Sp A ⟶ U.left) (m : ℤ) (y : Hrel (ZMod q) (sch.map (prU p ι U)) (tw q i) m)
    (h : LateralTheory.E.LeafKill1Pf.ptA q i p ι U t m y = 0) : LateralTheory.E.SecondDegreeKilling.rT q i p ι U t m y = 0 := by
  have c1 : LateralTheory.E.SecondDegreeKilling.prS p ι (t ≫ U.hom) ≫ phY p U t = phW p ι U t ≫ LateralTheory.E.LeafKill1Pf.prA p ι U t :=
    (pullback.lift_fst _ _ _).symm
  have hY : phY p U t ≫ pullback.fst (toBY p U) t = LateralTheory.E.SecondDegreeKilling.tY p U t := pullback.lift_fst _ _ _
  have hW : phW p ι U t ≫ LateralTheory.E.LeafKill1Pf.aW p ι U t = LateralTheory.E.SecondDegreeKilling.tW p ι U t := by
    apply pullback.hom_ext
    · simp only [Category.assoc, LateralTheory.E.LeafKill1Pf.aW, LateralTheory.E.SecondDegreeKilling.tW, phW, pullback.lift_fst,
        pullback.lift_fst_assoc]
    · simp only [Category.assoc, LateralTheory.E.LeafKill1Pf.aW, LateralTheory.E.SecondDegreeKilling.tW, phW, pullback.lift_snd, Category.comp_id]
  have key := LateralTheory.E.SecondDegreeKilling.Comp.rpl_comp q i (prU p ι U) (LateralTheory.E.LeafKill1Pf.prA p ι U t)
    (LateralTheory.E.SecondDegreeKilling.prS p ι (t ≫ U.hom)) (LateralTheory.E.LeafKill1Pf.aW p ι U t) (pullback.fst (toBY p U) t)
    (pullback.lift_fst _ _ _).symm (phW p ι U t) (phY p U t) c1
    (by rw [hY, hW]; exact (pullback.lift_fst _ _ _).symm) m y
  rw [LateralTheory.E.SecondDegreeKilling.Nbhd.rpl_congr q i _ _ _ _ _ _ _ (pullback.lift_fst _ _ _).symm hW hY m] at key
  show LateralTheory.E.SecondDegreeKilling.rT q i p ι U t m y = 0
  rw [LateralTheory.E.SecondDegreeKilling.rT, ← key]
  erw [h, map_zero]
end LateralTheory.E.LeafKill1V2Cut
