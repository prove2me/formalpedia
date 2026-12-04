-- Prove2me | solution 1 for GlobalTheory.PowTorusCoord.mul_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:29:00.620087+00:00
-- url     : https://prove2.me/submissions/bf0c0e13-984f-4b31-8556-3592e065986c

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_f8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RatioTrans
import Definitions.hex_73.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxMaps
import Definitions.hex_23.hex_23.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsPowGrpBaseChange
import Definitions.hex_f7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsMonHomOfComm
import Definitions.hex_89.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PowExt
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIsPowGrpSplitTorus
import Definitions.hex_3c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGrpPullbackThick
import Definitions.hex_a3.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtCoordCompatOfPow
import Definitions.hex_9b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GmCharPow
import Theorems.hex_7e.hex_7f.Thm_GlobalTheory_PowTorusCoord_val_box
import Theorems.hex_ed.hex_c5.Thm_GlobalTheory_CubBox_cubV_box
import Theorems.hex_bd.hex_52.Thm_P2M_GlobalTheory_TorusCoordPull_exists_good__38f148e1dff0
import Theorems.hex_45.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_add
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_72.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_cub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.PowTorusCoord
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusCoordPull GlobalTheory.PowLevelCompat GlobalTheory.SplitTorusPow
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D D' : DegPre R} (pD : IsPowDeg D' D j)
variable {T T' : Over (Spec (CommRingCat.of R))} (p : T ⟶ D.P.A) (p' : T' ⟶ D'.P.A) (ρ : Fin j → (T' ⟶ T))
  (hp : ∀ i, p' ≫ pD.pw.pr i = ρ i ≫ p)
namespace GlobalTheory.PowTorusCoord
theorem _root_.solution (hG : GlobalFnsSt) (t : ∀ χ : D.X, LB.Gen (LB.LinComb D.P.L (D.Oφ p χ) Oinvε))
    (a : ∀ χ : D'.X, LB.Gen (LB.LinComb D'.P.L (D'.Oφ p' χ) Oinvε))
    (H : ∀ x, BoxMaps pD p p' ρ hp x (a x) (fun i => t (pD.xe x i)))
    (hm : ∀ χ χ' : D.X, LB.Gen.Corr D.P.L _ _ _ _
      (LB.mulGen D.P.L _ _ _ _ (t (χ + χ'))
        (LB.pullGen D.P.L (thφ D.P.A (x3 D.P.A)) thε D.cub.t
          (lift (toUnit _ ≫ D.c χ) (lift (toUnit _ ≫ D.c χ') p)).left))
      (LB.mulGen D.P.L _ _ _ _ (t χ) (t χ'))) (χ χ' : D'.X) :
    LB.Gen.Corr D'.P.L _ _ _ _
      (LB.mulGen D'.P.L _ _ _ _ (a (χ + χ'))
        (LB.pullGen D'.P.L (thφ D'.P.A (x3 D'.P.A)) thε D'.cub.t
          (lift (toUnit _ ≫ D'.c χ) (lift (toUnit _ ≫ D'.c χ') p')).left))
      (LB.mulGen D'.P.L _ _ _ _ (a χ) (a χ')) := by
  refine corr_of_val D'.P.isLB fun y J' hJ' => ?_
  obtain ⟨J, hJ⟩ := exists_good' D.P.isLB y
  have va : ∀ x, (omg pD y J J' (p' * cP D' T' x).left)⁻¹ * omg pD y J J' (cP D' T' x).left *
      omg pD y J J' p'.left * (omg pD y J J' (1 : T' ⟶ D'.P.A).left)⁻¹ * val (a x) (𝟙 T'.left) y J' =
      ∏ i, val (t (pD.xe x i)) (ρ i).left y J := fun x => by
    have := val_box pD p p' ρ hp (H x) (𝟙 T') hJ hJ'
    simpa only [Category.id_comp, Over.id_left] using this
  have c : cubV D'.cub y J' (cP D' T' χ) (cP D' T' χ') p' *
      (omg pD y J J' (cP D' T' χ * cP D' T' χ' * p').left * (omg pD y J J' (cP D' T' χ * cP D' T' χ').left)⁻¹ *
        (omg pD y J J' (cP D' T' χ * p').left)⁻¹ * (omg pD y J J' (cP D' T' χ' * p').left)⁻¹ *
        omg pD y J J' (cP D' T' χ).left * omg pD y J J' (cP D' T' χ').left * omg pD y J J' p'.left *
        (omg pD y J J' (1 : T' ⟶ D'.P.A).left)⁻¹) = _ :=
    GlobalTheory.CubBox.cubV_box hG R j D D' pD T' y J J' hJ hJ' (cP D' T' χ) (cP D' T' χ') p'
  have m : ∀ i, val (t (pD.xe (χ + χ') i)) (ρ i).left y J *
      cubV D.cub y J (cP D' T' χ ≫ pD.pw.pr i) (cP D' T' χ' ≫ pD.pw.pr i) (p' ≫ pD.pw.pr i) =
      val (t (pD.xe χ i)) (ρ i).left y J * val (t (pD.xe χ' i)) (ρ i).left y J := fun i => by
    have vc := val_cub D.cub (ρ i) hJ (cP D T (pD.xe χ i)) (cP D T (pD.xe χ' i)) p
    rw [comp_cP, comp_cP] at vc
    rw [cPoint_proj, cPoint_proj, hp, map_add, Pi.add_apply]
    exact ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) rfl vc)).symm.trans
      ((val_corr hJ (hm (pD.xe χ i) (pD.xe χ' i)) (ρ i).left).trans (val_mul hJ _ _ _))
  have m' := Finset.prod_congr (s₁ := Finset.univ) rfl fun i _ => m i
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← c, ← va, ← va, ← va, cPoint_add, mul_comm p', mul_comm p',
    mul_comm p'] at m'
  have vc := val_cub D'.cub (𝟙 T') hJ' (cP D' T' χ) (cP D' T' χ') p'
  rw [Category.id_comp, Category.id_comp, Category.id_comp] at vc
  refine ((val_mul hJ' _ _ _).trans (congrArg₂ (· * ·) rfl vc)).trans (Eq.trans ?_ (val_mul hJ' _ _ _).symm)
  show val (a (χ + χ')) (𝟙 T'.left) y J' * cubV D'.cub y J' (cP D' T' χ) (cP D' T' χ') p' =
    val (a χ) (𝟙 T'.left) y J' * val (a χ') (𝟙 T'.left) y J'
  apply Additive.ofMul.injective
  have m'' := congrArg Additive.ofMul m'
  simp only [ofMul_mul, ofMul_inv] at m'' ⊢
  linear_combination (norm := abel) m''
end GlobalTheory.PowTorusCoord
