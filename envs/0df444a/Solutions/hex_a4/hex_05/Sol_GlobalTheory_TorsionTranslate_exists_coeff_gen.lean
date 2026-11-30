-- Prove2me | solution 1 for GlobalTheory.TorsionTranslate.exists_coeff_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:28:16.511246+00:00
-- url     : https://prove2.me/submissions/561543ee-2081-4c87-a69e-69627096a6cc

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_ae.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariant
import Definitions.hex_e3.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTranslateTorsion
import Theorems.hex_7b.hex_93.Thm_GlobalTheory_TorsionTranslate_comp_pt
import Theorems.hex_48.hex_4f.Thm_GlobalTheory_TorsionTranslate_exists_square
import Theorems.hex_64.hex_38.Thm_GlobalTheory_TorsionTranslate_prod_famB
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_32.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cub
import Theorems.hex_72.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_cub
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory
open GlobalTheory.TorsionTranslate
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R}
variable {D : DegData R I} {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
namespace GlobalTheory.TorsionTranslate
theorem _root_.solution (D : DegPre R) (k : ℕ) (gp : GtPt D (𝟙_ (Over (Spec (CommRingCat.of R)))))
    (hb : gp.b ^ k = 1) (ν : LB.Gen (LB.LinComb D.P.L (K := Fin 2) ![eSec D.P.A, gp.b.left] (DegPre.lineε k)))
    (hν : ν.IsGen) (α : D.X) :
    ∃ u : LB.Gen (LB.LinComb D.P.L (Sum.elim (D.famφB α)
        (fun i => (𝟙 D.P.A * (toUnit D.P.A ≫ gp.b)).left ≫ D.famφB α i)) (DegPre.deltaε k)),
      u.IsGen ∧ ∀ (T : Over (Spec (CommRingCat.of R))) (ρ : T ⟶ D.P.A) (z : T.left) (J), Good D.P.L z J →
        val u ρ.left z J = cubN (cubV D.cub z J) k 1 (toUnit T ≫ gp.b) ρ * val ν (toUnit T).left z J *
          (cubV D.cub z J (DVR.cP D T α) ρ (toUnit T ≫ gp.b))⁻¹ * val (gp.s α) (toUnit T).left z J := by
  obtain ⟨N, hN, vN⟩ := exists_square D.cub k gp.b hb ν hν
  obtain ⟨u, hu, vu⟩ := exists_gen D.P.isLB (φ' := Sum.elim (D.famφB α)
        (fun i => (𝟙 D.P.A * (toUnit D.P.A ≫ gp.b)).left ≫ D.famφB α i)) (ε' := DegPre.deltaε k) (fun V _ h => by
      have p₁ := prod_cub (DVR.cP D _ α) (𝟙 D.P.A) (toUnit D.P.A ≫ gp.b) h
      have p₂ : ∏ i, h ((toUnit D.P.A).left ≫ DegPre.gtφT D _ gp.b α i) ^ DegPre.gtε i =
          (h (DVR.cP D _ α * (toUnit D.P.A ≫ gp.b)).left)⁻¹ * h (DVR.cP D _ α).left * h (toUnit D.P.A ≫ gp.b).left *
            (h (1 : D.P.A ⟶ D.P.A).left)⁻¹ := by
        have e₀ : (toUnit D.P.A).left ≫ DegPre.gtφT D _ gp.b α 0 = (DVR.cP D _ α * (toUnit D.P.A ≫ gp.b)).left :=
          congrArg (fun q => q.left) ((MonObj.comp_mul (toUnit D.P.A) (DVR.cP D _ α) gp.b).trans
            (by rw [DVR.comp_cP]))
        have e₁ : (toUnit D.P.A).left ≫ DegPre.gtφT D _ gp.b α 1 = (DVR.cP D _ α).left :=
          congrArg (fun q => q.left) (DVR.comp_cP D (toUnit D.P.A) α)
        have e₃ : (toUnit D.P.A).left ≫ DegPre.gtφT D _ gp.b α 3 = (1 : D.P.A ⟶ D.P.A).left :=
          congrArg (fun q : _ ⟶ D.P.A => q.left) (MonObj.comp_one (M := D.P.A) (toUnit D.P.A))
        rw [Fin.prod_univ_four, e₀, e₁, e₃]
        show _ ^ (-1 : ℤ) * _ ^ (1 : ℤ) * _ ^ (1 : ℤ) * _ ^ (-1 : ℤ) = _
        rw [zpow_one, zpow_one, zpow_neg_one, zpow_neg_one]; rfl
      have p₃ := prod_famB D (𝟙 _) α k h
      have p₄ := prod_famB D (𝟙 D.P.A * (toUnit D.P.A ≫ gp.b)) α k h
      simp only [Over.id_left, Category.id_comp] at p₃ p₁
      refine Eq.trans (DVR.prod_sum₂ (K := Fin 2 ⊕ thK) (K' := Fin 4) (U := V) _
        (DVR.prod_sum₂ (K := Fin 2) (K' := thK) (U := V) _ (Fin.prod_univ_two _) (DVR.prod_neg _ _ p₁)) p₂)
        (Eq.trans ?_ (DVR.prod_sum₂ (K := Fin 4) (K' := Fin 4) (U := V) _ p₃ (DVR.prod_neg _ _ p₄)).symm)
      rw [← _root_.mul_assoc (DVR.cP D _ α)]
      apply Additive.ofMul.injective
      simp only [Sum.elim_inl, Matrix.cons_val, ofMul_mul, ofMul_inv, ofMul_zpow]
      module)
    (LB.mulGen D.P.L _ _ _ _ (LB.mulGen D.P.L _ _ _ _ N (LB.invGen D.P.L _ _
      (LB.pullGen D.P.L (thφ D.P.A (x3 D.P.A)) thε D.cub.t
        (lift (DVR.cP D _ α) (lift (𝟙 D.P.A) (toUnit D.P.A ≫ gp.b))).left)))
      (LB.pullGen D.P.L _ _ (gp.s α) (toUnit D.P.A).left))
    (DVR.mulGen_isGen _ _ _ _ _ _ _ (DVR.mulGen_isGen _ _ _ _ _ _ _ hN (DVR.invGen_isGen _ _ _ _
      (DVR.pullGen_isGen _ _ _ _ D.cub.isGen _))) (DVR.pullGen_isGen _ _ _ _ (gp.isGen α) _))
  refine ⟨u, hu, fun T ρ z J hJ => (vu _ _ z J hJ).trans ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·)
    ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) (vN T ρ z J hJ) ((val_inv _ _).trans (congrArg (·⁻¹)
      ((val_cub D.cub ρ hJ _ _ _).trans ?_))))) ((val_pull hJ _ _ _).trans ?_)))⟩
  · rw [DVR.comp_cP, comp_pt, Category.comp_id]
  · rw [← Over.comp_left, comp_toUnit]
end GlobalTheory.TorsionTranslate
