-- Prove2me | solution 1 for GlobalTheory.BoxQk.exists_boxGt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:51:15.803908+00:00
-- url     : https://prove2.me/submissions/f9a1a0c0-3fc3-4f83-8b74-016d9d7d14f1

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_f8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RatioTrans
import Definitions.hex_73.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxMaps
import Theorems.hex_38.hex_17.Thm_GlobalTheory_BoxQk_exists_box_maps
import Theorems.hex_9c.hex_2e.Thm_P2M_GlobalTheory_BoxQk_gt__pr_1ad896760bc3
import Theorems.hex_43.hex_fb.Thm_P2M_GlobalTheory_BoxQk_omL_one__a4c0704d5ad7
import Theorems.hex_0d.hex_91.Thm_GlobalTheory_BoxQk_maps_val
import Theorems.hex_43.hex_7a.Thm_GlobalTheory_BoxQk_th_box
import Theorems.hex_d9.hex_58.Thm_GlobalTheory_BoxQk_alg_mul
import Theorems.hex_9a.hex_49.Thm_GlobalTheory_BoxFamily_exists_good_at
import Theorems.hex_45.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_add
import Theorems.hex_4f.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gt_mul
import Theorems.hex_5f.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cPoint_zero
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_31.hex_c6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_cubAt
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxQk
open GlobalTheory.BoxFamily
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D' D : DegPre R} (pD : IsPowDeg D' D j)
  {F : Type} [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.BoxQk
theorem _root_.solution (hG : GlobalFnsSt) (g : Fin j → GtPtF D F) : ∃ g' : GtPtF D' F, IsBoxGtF pD F g' g := by
  let b' : TF (R := R) F ⟶ D'.P.A := pD.pw.lim.lift (Fan.mk _ fun i => (g i).b)
  have hb : ∀ i, b' ≫ pD.pw.pr i = (g i).b := fun i => pD.pw.lim.fac (Fan.mk _ fun i => (g i).b) ⟨i⟩
  choose s hs hm using fun χ : D'.X => exists_box_maps pD.w pD.w_gen D.P.isLB D'.P.isLB (fun _ => 𝟙 _)
    (gtφ_pr pD b' (fun i => (g i).b) hb χ) (fun i => (g i).s (pD.xe χ i)) (fun i => (g i).isGen _)
  refine ⟨⟨b', s, hs, corr_of_val D'.P.isLB fun y J' hJ' => ?_, fun χ χ' => corr_of_val D'.P.isLB fun y J' hJ' => ?_⟩,
    hb, fun χ => ⟨_, hm χ⟩⟩
  · obtain ⟨J, hJ⟩ := exists_good_at D.P.isLB y
    have e := maps_val pD hJ hJ' _ _ _ (hm 0)
    rw [cPoint_zero, omL_one', _root_.one_mul] at e
    refine e.trans ((Finset.prod_eq_one fun i _ => ?_).trans (val_one _).symm)
    have z : pD.xe 0 i = 0 := by rw [map_zero]; rfl
    exact (congrArg (fun χ => val ((g i).s χ) (𝟙 _) y J) z).trans
      ((val_corr hJ (g i).s_zero _).trans (val_one _))
  · obtain ⟨J, hJ⟩ := exists_good_at D.P.isLB y
    refine (val_mul hJ' _ _ _).trans ((congrArg₂ (· * ·) rfl (val_cubAt hJ' _ _ _)).trans
      (Eq.trans ?_ (val_mul hJ' _ _ _).symm))
    have e := th_box pD hJ hJ' hG (cP D' _ χ) (cP D' _ χ') b'
    rw [← cPoint_add] at e
    refine alg_mul (maps_val pD hJ hJ' _ _ _ (hm χ)) (maps_val pD hJ hJ' _ _ _ (hm χ'))
      (maps_val pD hJ hJ' _ _ _ (hm (χ + χ'))) e ?_
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have z : pD.xe (χ + χ') i = pD.xe χ i + pD.xe χ' i := by rw [map_add]; rfl
    have e₂ := gt_mul (𝟙 (TF (R := R) F)) hJ (g i) (pD.xe χ i) (pD.xe χ' i)
    rw [Category.id_comp, Over.id_left] at e₂
    rw [cPoint_pr, cPoint_pr, hb]
    exact (congrArg₂ (· * ·) (congrArg (fun χ => val ((g i).s χ) (𝟙 _) y J) z) rfl).trans e₂
end GlobalTheory.BoxQk
