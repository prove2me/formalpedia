-- Prove2me | solution 1 for GlobalTheory.ExpInt.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:44:37.093851+00:00
-- url     : https://prove2.me/submissions/603dd4f8-2117-4714-9b4e-f24df2cee94c

import Mathlib
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_7c.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_WeightedChartPullback_WeightIndep
import Definitions.hex_43.hex_29.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DvdOfAppEqZeroOfIsAffineOpen
import Definitions.hex_06.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PGAppEqZeroIff
import Definitions.hex_9c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSecIsMul
import Definitions.hex_9b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CstDvdOfCstMulEqZero
import Definitions.hex_bf.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionOfIntegralSectionIsIntegral
import Theorems.hex_69.hex_e4.Thm_GlobalTheory_ExpInt_secScal_sval
import Theorems.hex_05.hex_59.Thm_GlobalTheory_ExpInt_gs_scal
import Theorems.hex_d7.hex_d0.Thm_GlobalTheory_ExpInt_exists_secIsMul
import Theorems.hex_39.hex_9d.Thm_GlobalTheory_ExpInt_secIsMul_trans
import Theorems.hex_db.hex_12.Thm_GlobalTheory_ExpInt_secIsMul_one
import Theorems.hex_b6.hex_22.Thm_GlobalTheory_ExpInt_secIsMul_symm
import Theorems.hex_6b.hex_2c.Thm_GlobalTheory_ExpInt_secIsMul_of_generic
import Theorems.hex_a1.hex_92.Thm_GlobalTheory_ExpInt_isUnit_cst
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_30.hex_51.Thm_GlobalTheory_expandsAt_cancel_pow
import Theorems.hex_97.hex_84.Thm_GlobalTheory_expandsAt_secIsMul
import Theorems.hex_09.hex_d5.Thm_GlobalTheory_secIsMul_gs
import Theorems.hex_9e.hex_02.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_of_sval
import Theorems.hex_ef.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_sval
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_82.hex_69.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_weightIndep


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
open GlobalTheory GlobalTheory.ExpInt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
namespace GlobalTheory.ExpInt
theorem _root_.solution : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (ϖ : V), Irreducible ϖ → ∀ (D : DegData V (maximalIdeal V)) (A : PolAV (Spec (CommRingCat.of (FractionRing V)))) (G : Over (Spec (CommRingCat.of V))) [GrpObj G] [IsCommMonObj G] (U : UnifPre (maximalIdeal V) D A G) (k : ℕ) (σ : H0 U.LG.L k) (s : U.SecK k), GeneratorPullback.SecScal U.LG.L (fun _ : Fin 1 => pullback.fst G.hom (jK V)) (fun _ => ((k : ℕ) : ℤ)) s (fun _ : Fin 1 => 𝟙 G.left) (fun _ => ((k : ℕ) : ℤ)) σ (pullback.fst G.hom (jK V)) 1 → ∀ E : Fam D.toPre (FractionRing V) k, U.Expands k s E → ∃ g : ∀ α : D.toPre.X, D.toPre.SecB k α, (∀ e, U.ExpandsAt e k σ g) ∧ ∀ α, GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre (FractionRing V) α) (DegPre.famε k) (E.s α) (D.toPre.famφB α) (DegPre.famε k) (g α) (DegPre.prB D.toPre (FractionRing V)).left 1 := by
  intro V _ _ _ ϖ hϖ D A G _ _ U k σ s hs E hE
  obtain ⟨r, hr, σ₁, f₁, h₁, hf₁, hE₁⟩ := hE
  have := U.smooth
  have : Flat G.hom := inferInstance
  have hσ₁ : SecIsMul G.hom r σ₁ σ := secIsMul_of_generic G U.LG.isLB k σ σ₁ s r hs h₁
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hϖ
  obtain ⟨σ₂, hσ₂⟩ := exists_secIsMul (p := G.hom) (u⁻¹ : Vˣ).val σ₁
  choose f₂ hf₂ using fun α => exists_secIsMul (p := D.toPre.P.A.hom) (u⁻¹ : Vˣ).val (f₁ α)
  have hE₂ : ∀ e, U.ExpandsAt e k σ₂ f₂ := fun e =>
    expandsAt_secIsMul V _ D A G U e k _ σ₁ σ₂ f₁ f₂ hσ₂ hf₂ (hE₁ e)
  have hσ : SecIsMul G.hom (ϖ ^ n) σ₂ σ := by
    have := secIsMul_trans hσ₂ hσ₁
    rwa [Units.inv_mul_cancel_left] at this
  have hg : ∀ α, ∃ g : D.toPre.SecB k α, SecIsMul D.toPre.P.A.hom (ϖ ^ n) (f₂ α) g := fun α => by
    cases n with
    | zero => exact ⟨f₂ α, by rw [pow_zero]; exact secIsMul_one _⟩
    | succ m =>
      exact (GlobalTheory.ExtDiv.main V ϖ hϖ D A G U m k α (f₂ α)).1 (WeightPf.weightIndep V _ D A G U m k σ₂ f₂
        ((GlobalTheory.ThickDiv.main V ϖ hϖ G _ σ₂ m).2 ⟨σ, hσ⟩) (hE₂ m) α)
  choose g hg using hg
  refine ⟨g, fun e => expandsAt_cancel_pow V ϖ hϖ D A G U e n k σ σ₂ g f₂ hσ hg (hE₂ _), fun α => ?_⟩
  refine SectionScalarValuation.secScal_of_sval D.toPre.P.isLB fun y J hJ => ?_
  have e₁ := secScal_sval (hf₁ α) (𝟙 _) y hJ
  have e₂ : sval (f₁ α) (𝟙 _ ≫ (DegPre.prB D.toPre (FractionRing V)).left) y J = _ *
      sval (g α) (𝟙 _ ≫ (DegPre.prB D.toPre (FractionRing V)).left) y J :=
    secIsMul_gs (secIsMul_trans (secIsMul_symm (hf₂ α)) (hg α)) _ y _ (hJ.mem _ _)
  rw [Category.assoc, Over.w] at e₂
  rw [e₂, gs_scal] at e₁
  refine (IsUnit.mul_right_inj ?_).1 e₁
  have e₃ : 𝟙 _ ≫ (DegPre.BF D.toPre (FractionRing V)).hom =
      ((fst (TF (R := V) (FractionRing V)) D.toPre.P.A).left ≫ jFK (R := V) (FractionRing V)) ≫ jK V := by
    rw [Category.id_comp, Category.assoc]
    exact (Over.w (fst (TF (R := V) (FractionRing V)) D.toPre.P.A)).symm
  rw [e₃]
  exact isUnit_cst _ y hr
end GlobalTheory.ExpInt
