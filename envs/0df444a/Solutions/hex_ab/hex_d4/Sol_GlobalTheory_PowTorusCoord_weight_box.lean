-- Prove2me | solution 1 for GlobalTheory.PowTorusCoord.weight_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:51:06.936906+00:00
-- url     : https://prove2.me/submissions/5143f069-bf79-471f-9b91-9224e349b70d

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
import Theorems.hex_5d.hex_2c.Thm_GlobalTheory_PowTorusCoord_gm_char_pow
import Theorems.hex_7e.hex_7f.Thm_GlobalTheory_PowTorusCoord_val_box
import Theorems.hex_aa.hex_9a.Thm_GlobalTheory_TorusCoordPull_val_charGen
import Theorems.hex_bd.hex_52.Thm_P2M_GlobalTheory_TorusCoordPull_exists_good__38f148e1dff0
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
  {S : Scheme.{0}} {s : S ⟶ Spec (CommRingCat.of R)} {G G' : Over S} [GrpObj G] [GrpObj G']
  (p : (Over.map s).obj G ⟶ D.P.A) (p' : (Over.map s).obj G' ⟶ D'.P.A) (σ : Fin j → (G' ⟶ G))
  (hσ : ∀ i, IsMonHom (σ i)) (hp : ∀ i, p' ≫ pD.pw.pr i = (Over.map s).map (σ i) ≫ p) {χ : D'.X}
  {a : LB.Gen (LB.LinComb D'.P.L (D'.Oφ p' χ) Oinvε)}
  {t : ∀ i, LB.Gen (LB.LinComb D.P.L (D.Oφ p (pD.xe χ i)) Oinvε)}
  (H : BoxMaps pD p p' (fun i => (Over.map s).map (σ i)) hp χ a t)
include hσ H
namespace GlobalTheory.PowTorusCoord
theorem _root_.solution (κ : splitTorus S D.X ⟶ G) (κ' : splitTorus S D'.X ⟶ G')
    (hκ : ∀ i, κ' ≫ σ i = torusMap S (incl pD.xe i) ≫ κ)
    (aO : (Over.map s).map (lift (fst (splitTorus S D'.X) G' ≫ κ') (snd _ _) ≫ μ[G']) ≫ p' =
      (Over.map s).map (snd (splitTorus S D'.X) G') ≫ p')
    (hw : ∀ i, LB.Gen.Corr D.P.L _ _ _ _
      (LB.pullGen D.P.L _ _ (t i) (lift (fst (splitTorus S D.X) G ≫ κ) (snd _ _) ≫ μ[G]).left)
      (LB.mulGen D.P.L _ _ _ _ (charGen D.X G D.P.L (pD.xe χ i))
        (LB.pullGen D.P.L _ _ (t i) (snd (splitTorus S D.X) G).left))) :
    LB.Gen.Corr D'.P.L _ _ _ _
      (LB.pullGen D'.P.L _ _ a (lift (fst (splitTorus S D'.X) G' ≫ κ') (snd _ _) ≫ μ[G']).left)
      (LB.mulGen D'.P.L _ _ _ _ (charGen D'.X G' D'.P.L χ)
        (LB.pullGen D'.P.L _ _ a (snd (splitTorus S D'.X) G').left)) := by
  refine corr_of_val D'.P.isLB fun y J' hJ' => ?_
  obtain ⟨J, hJ⟩ := exists_good' D.P.isLB y
  have v₃ : ∀ i, val (t i) ((lift (fst (splitTorus S D'.X) G' ≫ κ') (snd _ _) ≫ μ[G']) ≫ σ i).left y J =
      gm (fst (splitTorus S D'.X) G' ≫ torusMap S (incl pD.xe i)).left y ⊤ (charUnit _ D.X (pD.xe χ i)) *
        val (t i) (snd (splitTorus S D'.X) G' ≫ σ i).left y J := fun i => by
    have := hσ i
    let N : splitTorus S D'.X ⊗ G' ⟶ splitTorus S D.X ⊗ G := torusMap S (incl pD.xe i) ⊗ₘ σ i
    have n₁ : N ≫ fst _ _ = fst _ _ ≫ torusMap S (incl pD.xe i) := tensorHom_fst _ _
    have n₂ : N ≫ snd _ _ = snd _ _ ≫ σ i := tensorHom_snd _ _
    have n₃ : N ≫ (lift (fst (splitTorus S D.X) G ≫ κ) (snd _ _) ≫ μ[G]) =
        (lift (fst (splitTorus S D'.X) G' ≫ κ') (snd _ _) ≫ μ[G']) ≫ σ i := by
      rw [← Hom.mul_def, ← Hom.mul_def, MonObj.comp_mul, MonObj.mul_comp, ← Category.assoc, n₁, n₂, Category.assoc,
        Category.assoc, hκ]
    rw [← n₁, ← n₂, ← n₃]
    exact (val_pull hJ _ _ _).symm.trans ((val_corr hJ (hw i) N.left).trans ((val_mul hJ _ _ _).trans
      (congrArg₂ (· * ·) (val_charGen _ _ _ _ _ _ _) (val_pull hJ _ _ _))))
  have b₁ := val_box pD p p' _ hp H ((Over.map s).map (lift (fst (splitTorus S D'.X) G' ≫ κ') (snd _ _) ≫ μ[G']))
    (y := y) hJ hJ'
  have b₂ := val_box pD p p' _ hp H ((Over.map s).map (snd (splitTorus S D'.X) G')) (y := y) hJ hJ'
  rw [aO] at b₁
  have v₄ := b₁.trans ((Finset.prod_congr rfl fun i _ => v₃ i).trans (Finset.prod_mul_distrib.trans
    ((congrArg₂ (fun u v : (((Over.map s).obj (splitTorus S D'.X ⊗ G')).left.presheaf.stalk y)ˣ => u * v)
      (gm_char_pow pD.xe _ y χ).symm b₂.symm).trans (mul_left_comm _ _ _))))
  have v₅ := mul_left_cancel v₄
  refine (val_pull hJ' _ _ _).trans (Eq.trans ?_ ((val_mul hJ' _ _ _).trans
    (congrArg₂ (· * ·) (val_charGen _ _ _ _ _ _ _) (val_pull hJ' _ _ _))).symm)
  rw [Category.id_comp, Category.id_comp, Category.id_comp]
  exact v₅
end GlobalTheory.PowTorusCoord
