-- Prove2me | solution 1 for GlobalTheory.PullbackValuation.vge_reflect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:56:19.903903+00:00
-- url     : https://prove2.me/submissions/440cfa62-9135-444a-a6e1-cd3c08bf6e7b

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_9e.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullbackValuationInvarianceOf
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfEq
import Definitions.hex_61.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralBasis
import Theorems.hex_b5.hex_57.Thm_GlobalTheory_PullbackValuation_val_reflect
import Theorems.hex_d2.hex_f4.Thm_GlobalTheory_PullbackValuation_cst_sum
import Theorems.hex_05.hex_a5.Thm_GlobalTheory_PullbackValuation_cst_prB
import Theorems.hex_64.hex_e2.Thm_GlobalTheory_PullbackValuation_gs_gF
import Theorems.hex_bc.hex_cd.Thm_GlobalTheory_PullbackValuation_exists_integral_basis
import Theorems.hex_30.hex_01.Thm_GlobalTheory_PullbackValuation_div_of_mulA
import Theorems.hex_58.hex_7e.Thm_GlobalTheory_IntegralCoord_gs_appTop
import Theorems.hex_ac.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_v_alg_nonneg
import Theorems.hex_9e.hex_02.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_of_sval
import Theorems.hex_a5.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_sval_lin
import Theorems.hex_f4.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_DVR_act_nsmul
import Theorems.hex_63.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_one
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff
import Theorems.hex_6f.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_pullMulSec
import Theorems.hex_b1.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_mul
import Theorems.hex_29.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_H1_sval_scal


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.PullbackValuation
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR.SectionScalarValuation
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
namespace GlobalTheory.PullbackValuation
theorem _root_.solution (hL : Laws) (hT : TwistBaseChangeStatement) {ϖ : V} (hϖ : Irreducible ϖ)
    (D : DegData V (maximalIdeal V)) (F : Type) [Field F] [Algebra (FractionRing V) F]
    (v : AddValuation F (WithTop ℚ)) (hv : ValOver ϖ F v)
    {O : Type} [CommRing O] [StarRing O] [Module O D.toPre.X] (oa : D.toPre.OAct O) (w0 : O)
    (hw : TraceFormTwistIso D.toPre oa w0) (a : O) (N : ℕ) (hN : 1 ≤ N) (haa : a * star a = (N : O)) (haa' : star a * a = (N : O))
    (k : ℕ) (hk : 1 ≤ k) (s : Fam D.toPre F k) (s' : Fam D.toPre F (k * N)) (hP : PullAl D F oa a k N s s')
    (χ : D.toPre.X) (q : ℚ) (hq : VGe D F v (k * N) (star a • χ) (s'.s (star a • χ)) q) :
    VGe D F v k χ (s.s χ) q := by
  classical
  have hLB := D.toPre.P.isLB
  obtain ⟨u, hu, hcu, hrel⟩ := hP.1 χ
  obtain ⟨m, ψ, δ, e, he, hF, ve⟩ := pullGen_one hL.globalFns D F oa w0 hw a N hN haa' k χ u hu hcu
  obtain ⟨n₁, b₀, b, hbv, hbs, hbu, hbV⟩ := exists_integral_basis hT D.toPre F k hk χ
  obtain ⟨n₂, c₀, -, -, -, hcu, hcV⟩ := exists_integral_basis hT D.toPre F (k * N) (Nat.mul_pos hk hN) (star a • χ)
  obtain ⟨x, hx⟩ := hbs (s.s χ)
  obtain ⟨n, a₀, τ, τF, hτ, hva, hsum⟩ := hq

  have hM : ∀ i, ∃ M : Fin n₂ → V, ∀ (Z : Scheme.{0}) (r : Z ⟶ D.toPre.P.A.left) (z : Z) J, Good D.toPre.P.L z J →
      sval (b₀ i) (r ≫ (oa.onB.act a).left) z J * (val e r z J).val =
        ∑ l, cst (r ≫ D.toPre.P.A.hom) z (M l) * sval (c₀ l) r z J := fun i => by
    obtain ⟨β, hβ⟩ := exists_sec hLB hF (pullMulSec (b₀ i) (oa.onB.act a).left e he)
    obtain ⟨M, hM⟩ := hcV β
    exact ⟨M, fun Z r z J hJ => ((hβ Z r z J hJ).trans (sval_pullMulSec _ _ _ he r z hJ)).symm.trans (hM Z r z J hJ)⟩
  choose M hM using hM
  choose P hP' using fun i => hcV (τ i)
  have a₁ : (aF D F oa a).left ≫ (fst (TF (R := V) F) D.toPre.P.A).left = (fst (TF (R := V) F) D.toPre.P.A).left :=
    congrArg (fun q => q.left) (lift_fst (fst _ _) (DegPre.prB D.toPre F ≫ oa.onB.act a))
  have a₂ : (aF D F oa a).left ≫ (DegPre.prB D.toPre F).left = (DegPre.prB D.toPre F).left ≫ (oa.onB.act a).left :=
    congrArg (fun q => q.left) (lift_snd (fst _ _) (DegPre.prB D.toPre F ≫ oa.onB.act a))
  have cp : ∀ (y : (DegPre.BF D.toPre F).left) (t : V),
      cst ((DegPre.prB D.toPre F).left ≫ D.toPre.P.A.hom) y t =
        cst (fst (TF (R := V) F) D.toPre.P.A).left y (toF V F t) := fun y t => by
    have := cst_prB D.toPre F (𝟙 _) y t
    rwa [Category.id_comp, Category.id_comp] at this

  have coord : (fun l => ∑ i, x i * toF V F (M i l)) = fun l => ∑ i, a₀ i * toF V F (P i l) := by
    refine hcu _ _ fun y J hJ => ?_
    have e₁ := (secRel_iff hLB _ _ _ _ _ _ _ _ _ u).1 hrel _ (𝟙 _) y J hJ
    have e₂ := sval_lin (fun i => gF D.toPre F (x i)) b hx (𝟙 _ ≫ (aF D F oa a).left) y hJ
    have e₃ := sval_lin (fun i => gF D.toPre F (a₀ i)) τF hsum (𝟙 _) y hJ
    rw [e₂, e₃, ve _ _ y J hJ, Finset.sum_mul] at e₁
    simp only [gs_gF, hbv _ _ _ y J hJ, H1.sval_scal (hτ _) _ y hJ, Category.id_comp, a₁, a₂, _root_.mul_assoc,
      hM _ _ _ y J hJ, hP' _ _ _ y J hJ, cp] at e₁
    simp only [cst_sum, H1.cst_mul, Finset.sum_mul, Finset.mul_sum, _root_.mul_assoc] at e₁ ⊢
    rw [Finset.sum_comm, ← e₁, Finset.sum_comm]
  have hinj : Function.Injective (toF V F) := (algebraMap (FractionRing V) F).injective.comp (IsFractionRing.injective V _)
  have h0 : ∀ t, 0 ≤ v (toF V F t) := GC.v_alg_nonneg hϖ hv
  have h1 : 0 < v (toF V F ϖ) := by
    have := hv (algebraMap V (FractionRing V) ϖ) 1 ⟨1, by simp⟩
    exact lt_of_lt_of_eq (by exact_mod_cast (zero_lt_one : (0 : ℚ) < 1)) this.symm
  have hm : oa.onB.act (star a) ≫ oa.onB.act a = mulA D.toPre.P.A N := by
    rw [← oa.onB.map_mul, haa, ← _root_.mul_one (N : O), act_nsmul, oa.onB.map_one]
  refine ⟨n₁, x, b₀, b, fun i => secScal_of_sval hLB fun y J hJ => (hbv i _ (𝟙 _) y J hJ).symm, ?_, hx⟩
  refine val_reflect (toF V F) hϖ v hinj h0 h1 M (fun t ht => ?_) x _ (fun l => ?_)
  · let σ : D.toPre.SecB k χ :=
      secComb (fun i => D.toPre.P.A.hom.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of V)).inv.hom (t i))) b₀
    have hσ : ∀ (Z : Scheme.{0}) (r : Z ⟶ D.toPre.P.A.left) (z : Z) J, Good D.toPre.P.L z J →
        sval σ r z J = ∑ i, cst (r ≫ D.toPre.P.A.hom) z (t i) * sval (b₀ i) r z J := fun Z r z J hJ =>
      (sval_lin (s := σ) _ b₀ (fun j => rfl) r z hJ).trans (Finset.sum_congr rfl fun i _ =>
        congrArg₂ (· * ·) (GlobalTheory.IntegralCoord.gs_appTop r D.toPre.P.A.hom z _) rfl)
    obtain ⟨σ', hσ'⟩ := div_of_mulA hL D.toPre hϖ.ne_zero N hN σ fun y J hJ => by
      rw [← Units.dvd_mul_right (u := val e (oa.onB.act (star a)).left y J), hσ _ _ y J hJ, ← hm, Over.comp_left,
        Finset.sum_mul]
      simp only [_root_.mul_assoc, hM _ _ _ y J hJ, Category.assoc, Over.w, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.dvd_sum fun l _ => ?_
      obtain ⟨w, hw⟩ := ht l
      simp only [← _root_.mul_assoc, ← H1.cst_mul]
      rw [← Finset.sum_mul, ← cst_sum, hw, H1.cst_mul, _root_.mul_assoc]
      exact dvd_mul_right _ _
    obtain ⟨w, hw'⟩ := hbV σ'
    have key := hbu (fun i => toF V F (t i)) (fun i => toF V F (ϖ * w i)) fun y J hJ => by
      have e₁ := hσ' _ (DegPre.prB D.toPre F).left y J hJ
      rw [hσ _ _ y J hJ, hw' _ _ y J hJ, Finset.mul_sum] at e₁
      simp only [← _root_.mul_assoc, ← H1.cst_mul, cp] at e₁
      simpa only [map_mul] using e₁
    exact fun i => ⟨w i, hinj (congrFun key i)⟩
  · rw [congrFun coord l]
    refine v.map_le_sum fun i _ => ?_
    rw [AddValuation.map_mul]
    calc ((q : ℚ) : WithTop ℚ) = ((q : ℚ) : WithTop ℚ) + 0 := (add_zero _).symm
      _ ≤ _ := add_le_add (hva i) (h0 _)
end GlobalTheory.PullbackValuation
