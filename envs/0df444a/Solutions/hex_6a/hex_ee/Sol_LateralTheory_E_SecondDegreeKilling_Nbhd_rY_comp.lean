-- Prove2me | solution 1 for LateralTheory.E.SecondDegreeKilling.Nbhd.rY_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:47:03.800006+00:00
-- url     : https://prove2.me/submissions/45242934-24a1-4d23-9ec8-f5fb711df89e

import Definitions.hex_2f.hex_64.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling
import Definitions.hex_c0.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_HkpullComp
import Definitions.hex_c5.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_LeafKill2Of
import Theorems.hex_1c.hex_53.Thm_LateralTheory_E_SecondDegreeKilling_Nbhd_rpl_congr
import Theorems.hex_88.hex_1c.Thm_LateralTheory_E_SecondDegreeKilling_Nbhd_resY_comp
import Theorems.hex_e5.hex_b7.Thm_LateralTheory_E_SecondDegreeKilling_Nbhd_resYW_comp
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_d9.hex_75.Thm_LateralTheory_E_SecondDegreeKilling_Comp_rpl_comp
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
open LateralTheory LateralTheory.E LateralTheory.E.SecondDegreeKilling LateralTheory.E.SecondDegreeKilling.Nbhd
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.SecondDegreeKilling.Comp
namespace LateralTheory.E.SecondDegreeKilling.Nbhd
theorem _root_.solution (q : ℕ) (i : ℤ) {B W Y : Scheme.{0}} (p : Y ⟶ B) (ι : W ⟶ B) {U U' U'' : B.Etale} (c : U'' ⟶ U')
    (a : U' ⟶ U) (m : ℤ) (z : Hrel (ZMod q) (sch.map (prU p ι U)) (tw q i) m) :
    rY q i p ι (c ≫ a) m z = rY q i p ι c m (rY q i p ι a m z) := by
  simp only [rY]
  have h1 : resYW p ι c ≫ prU p ι U' = prU p ι U'' ≫ resY p c := pullback.lift_fst _ _ _
  have h2 : resYW p ι a ≫ prU p ι U = prU p ι U' ≫ resY p a := pullback.lift_fst _ _ _
  rw [rpl_comp q i _ _ _ _ _ _ _ _ _ (by rw [Category.assoc, h2, ← Category.assoc (resYW p ι c), h1, Category.assoc])]
  exact congrFun (congrArg DFunLike.coe (rpl_congr q i _ _ _ _ _ _ _ _ (resYW_comp p ι c a) (resY_comp p c a) m)) z
end LateralTheory.E.SecondDegreeKilling.Nbhd
