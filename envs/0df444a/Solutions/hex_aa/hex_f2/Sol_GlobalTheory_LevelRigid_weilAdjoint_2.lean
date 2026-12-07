-- Prove2me | solution 2 for GlobalTheory.LevelRigid.weilAdjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:36:55.290905+00:00
-- url     : https://prove2.me/submissions/49830e55-1c7f-48fc-9ea0-345a8db8f13d

import Mathlib
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_20.hex_e5.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_RigidAndInjective
import Definitions.hex_70.hex_fd.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PairingIsoPullback
import Theorems.hex_29.hex_bd.Thm_GlobalTheory_LevelRigid_exists_weil
import Theorems.hex_88.hex_ac.Thm_GlobalTheory_LevelRigid_weilIs_iff
import Theorems.hex_ad.hex_8f.Thm_GlobalTheory_LevelRigid_ros_pair
import Theorems.hex_f6.hex_6f.Thm_GlobalTheory_MatchRigid_rigid
import Theorems.hex_d7.hex_ce.Thm_GlobalTheory_PairingLevels_Rep_rigid
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_49.Thm_GlobalTheory_WeilCube_IsRatio_rosati
import Theorems.hex_f7.hex_6b.Thm_GlobalTheory_WeilCube_weilIs_iff
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_3e.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_ros


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelRigid
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {L : RigLB A} (c : CubicalStr A L)
namespace GlobalTheory.LevelRigid
theorem _root_.solution (hG : GlobalFnsSt) (hC : CubeSt) : WeilAdjoint := by
  intro S _ P O _ _ o k T x y a e hx hy
  have := P.isAb.comm
  have := o.hom a
  have := o.hom (star a)
  obtain ⟨r, hr⟩ := P.rigid
  obtain ⟨⟨c⟩, -⟩ := hC S P ⟨P.L, r, P.isLB, hr⟩ rfl
  obtain ⟨u, hu, n⟩ := exists_ros hG P.isAb P.isLB _ _ (o.rosati a)
  have hx' : (x ≫ o.act a) ^ k = 1 := by rw [← MonObj.pow_comp, hx, MonObj.one_comp]
  have hy' : (y ≫ o.act (star a)) ^ k = 1 := by rw [← MonObj.pow_comp, hy, MonObj.one_comp]
  obtain ⟨w, hw⟩ := exists_weil c hx' hy
  refine (weilIs_iff c hG P.isAb hx' hy hw e).trans (weilIs_iff c hG P.isAb hx hy' (fun T' σ z J hJ => ?_) e).symm
  rw [hw T' σ z J hJ, ← Category.assoc, ← Category.assoc]
  exact ros_pair c hG P.isAb _ _ u hu n hJ (by rw [← MonObj.comp_pow, hx, MonObj.comp_one])
    (by rw [← MonObj.comp_pow, hy, MonObj.comp_one])
end GlobalTheory.LevelRigid
