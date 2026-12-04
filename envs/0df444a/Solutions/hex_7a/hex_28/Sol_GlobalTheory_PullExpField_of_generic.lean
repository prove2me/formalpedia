-- Prove2me | solution 1 for GlobalTheory.PullExpField.of_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:02:48.924793+00:00
-- url     : https://prove2.me/submissions/8b740b1e-c8d2-4265-b0cb-7e18965ef73b

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_85.hex_08.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionCommutesPullbackCmEndoFourLeStatement
import Definitions.hex_f3.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionPullbackSourceLevelOneStatement
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionOfIntegralSectionIsIntegralStatement
import Definitions.hex_3e.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralExpansionUniqueOfUniformizationStatement
import Definitions.hex_0b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralDegenerationFamilyBaseChangeExtensionFieStatement
import Definitions.hex_6c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PullAlExtensionFieldOfFractionStatement
import Definitions.hex_fa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PullAlLinearCombinationStatement
import Definitions.hex_05.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecLinIffComb
import Theorems.hex_de.hex_47.Thm_GlobalTheory_PullExpField_secLin_val
import Theorems.hex_f5.hex_37.Thm_GlobalTheory_PullExpField_constVal_mul
import Theorems.hex_f6.hex_1c.Thm_GlobalTheory_PullExpField_toF_ne_zero
import Theorems.hex_34.hex_83.Thm_GlobalTheory_PullExpField_hom_TF
import Theorems.hex_3f.hex_88.Thm_GlobalTheory_PullExpField_secLin_iff_comb
import Theorems.hex_f7.hex_27.Thm_GlobalTheory_PullExpField_expandsAt_zero
import Theorems.hex_e7.hex_a0.Thm_GlobalTheory_PullExpField_term
import Theorems.hex_05.hex_59.Thm_GlobalTheory_ExpInt_gs_scal
import Theorems.hex_b1.hex_b0.Thm_GlobalTheory_FieldBaseChange_secLin_iff_val
import Theorems.hex_9b.hex_c9.Thm_GlobalTheory_GenericCross_gs_scal
import Theorems.hex_04.hex_c5.Thm_GlobalTheory_T_pullAl_linear_combination
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.PullExpField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FieldBaseChange
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  {D : DegData V (maximalIdeal V)} {A : PolAV (Spec (CommRingCat.of (FractionRing V)))}
  {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G]
namespace GlobalTheory.PullExpField
theorem _root_.solution (hL : Laws) (U : Unif (maximalIdeal V) D A G) {O : Type} [Ring O] [StarRing O]
    [Module O D.toPre.X] (oa : D.toPre.OAct O) (a : O) (φ : G ⟶ G) (k N : ℕ) (hk : 1 ≤ k)
    (hB : ∀ (s : U.SecK k) (E : Fam D.toPre (FractionRing V) k), U.Expands k s E → ∀ s' : U.SecK (k * N),
      IsPullByEnd U φ k N s s' → ∃ E' : Fam D.toPre (FractionRing V) (k * N), U.Expands (k * N) s' E' ∧
        PullAl D (FractionRing V) oa a k N E E')
    (u : LB.Gen (LB.LinComb U.LG.L (K := Fin 2) ![gK, endK φ ≫ gK] ![((k * N : ℕ) : ℤ), -(k : ℤ)])) (hu : u.IsGen)
    (hc : LB.Gen.Corr U.LG.L _ _ _ _ (LB.pullGen U.LG.L _ _ u unitK)
      (LB.pullGen U.LG.L _ _ (GeneratorPullback.powGen U.LG.L _ _ U.LG.rig (k * (N - 1))) (jK V)))
    (F : Type) [Field F] [Algebra (FractionRing V) F]
    (σ' : U.SecGF F k) (s : Fam D.toPre F k) (hs : U.ExpandsG F k σ' s) (σ'' : U.SecGF F (k * N))
    (hσ : ∀ (y : (UnifPre.GF (G := G) F).left) (J), Good U.LG.L y J → sval σ'' (𝟙 _) y J =
      sval σ' ((TFK (R := V) F) ◁ (Over.pullback (jK V)).map φ).left y J *
        (val u (snd (TFK (R := V) F) ((Over.pullback (jK V)).obj G)).left y J).val) :
    ∃ s'' : Fam D.toPre F (k * N), PullAl D F oa a k N s s'' ∧ U.ExpandsG F (k * N) σ'' s'' := by
  obtain ⟨n, c, σ, f, h₁, h₂, h₃⟩ := hs
  choose t τ f' θ θ' ht hτ hθ hθ' hP hv using fun i => term hL U oa a φ k N hk hB u hu hc F (σ i) (f i) (h₁ i)
  have hs := (secLin_iff_comb c hθ s).1 h₃
  let c' : Fin n → F := fun i => c i * (toF V F (t i))⁻¹
  have hc' : ∀ i, c' i * toF V F (t i) = c i := fun i => inv_mul_cancel_right₀ (toF_ne_zero F (ht i)) _
  refine ⟨∑ i, c' i • θ' i, ?_, n, c', τ, f', hτ, ?_, (secLin_iff_comb c' hθ' _).2 rfl⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨t₀, -, -, θ₀, θ₀', -, -, -, -, hP₀, -⟩ :=
        term hL U oa a φ k N hk hB u hu hc F _ _ (fun e => expandsAt_zero U.toUnifPre e k)
      have := GlobalTheory.T.pullAl_linear_combination hL.globalFns V D F O oa a k N 1 one_pos (fun _ => 0) _ _ (fun _ => hP₀)
      rw [Fin.sum_univ_one, Fin.sum_univ_one, zero_smul, zero_smul] at this
      rw [hs, Fin.sum_univ_zero, Fin.sum_univ_zero]
      exact this
    · have := GlobalTheory.T.pullAl_linear_combination hL.globalFns V D F O oa a k N n hn c' _ _ hP
      simp only [smul_smul, hc'] at this
      rw [hs]
      exact this
  · refine (secLin_iff_val U.LG.isLB _ _ _ _).2 fun y J hJ => ?_
    rw [hσ y J hJ, secLin_val h₂ _ y hJ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e₁ : ((TFK (R := V) F) ◁ (Over.pullback (jK V)).map φ).left ≫
        (fst (TFK (R := V) F) ((Over.pullback (jK V)).obj G)).left =
        (fst (TFK (R := V) F) ((Over.pullback (jK V)).obj G)).left := by
      rw [← Over.comp_left, whiskerLeft_fst]
    have e₂ : ((TFK (R := V) F) ◁ (Over.pullback (jK V)).map φ).left ≫ UnifPre.gFK (G := G) F =
        ((snd (TFK (R := V) F) ((Over.pullback (jK V)).obj G)).left ≫ endK φ) ≫ gK := by
      rw [UnifPre.gFK, ← Category.assoc, ← Over.comp_left, whiskerLeft_snd, Over.comp_left, Category.assoc,
        Category.assoc]
      rfl
    have e₃ : (snd (TFK (R := V) F) ((Over.pullback (jK V)).obj G)).left ≫ pullback.snd G.hom (jK V) ≫ jK V =
        (fst (TFK (R := V) F) ((Over.pullback (jK V)).obj G)).left ≫ Spec.map (CommRingCat.ofHom (toF V F)) := by
      rw [← hom_TF, ← Category.assoc, ← Category.assoc]
      congr 1
      exact (Over.w (snd (TFK (R := V) F) ((Over.pullback (jK V)).obj G))).trans
        (Over.w (fst (TFK (R := V) F) ((Over.pullback (jK V)).obj G))).symm
    have e₄ := hv i _ (snd (TFK (R := V) F) ((Over.pullback (jK V)).obj G)).left y J hJ
    rw [e₃, constVal_specMap] at e₄
    rw [gs_scal, gs_scal, e₁, e₂, Category.id_comp, Category.id_comp]
    refine Eq.trans ?_ (congrArg _ e₄.symm)
    rw [← hc' i, constVal_mul]
    ring
end GlobalTheory.PullExpField
