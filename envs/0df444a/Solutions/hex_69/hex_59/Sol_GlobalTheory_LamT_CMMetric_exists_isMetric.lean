-- Prove2me | solution 1 for GlobalTheory.LamT.CMMetric.exists_isMetric
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:25:51.074894+00:00
-- url     : https://prove2.me/submissions/f0d5f838-05c0-4deb-aa40-2815abea22da

import Mathlib
import Definitions.hex_6f.hex_59.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IntegralOf
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_19.hex_52.Def_Formalism_LocalToGlobal_ProjectiveLattices_L2DefiniteCuspForms
import Definitions.hex_c1.hex_95.Def_Formalism_LocalToGlobal_ProjectiveLattices_NonnegIffOfLiesTotal
import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
import Definitions.hex_56.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_NonvanishingNearMaximum
import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_ba.hex_11.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_LambdaLowerBound
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_15.hex_71.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FibreSectionNowhereZeroOfGenerates
import Definitions.hex_87.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieBasisCoordinatesBijectiveTangent
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsFibreOfIffIsPolFibre
import Definitions.hex_fe.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_GramStdBasisPosDefAndHq
import Definitions.hex_5b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FormEqPiMulHermForm
import Definitions.hex_7d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsPolFibreOfKeyPB
import Definitions.hex_6a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LamLenOfIsHerm
import Definitions.hex_1c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LinearIndependentOfIsLieBasis
import Definitions.hex_12.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_UniversalTripleFibreKeyDataNonemptyField
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_UniversalTripleFibreKeyDataBaseChangeKeyPullback
import Definitions.hex_37.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_KeyPBIdOfKeyPB
import Definitions.hex_00.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsAppellHumbertUniformisationOfKeyDatumIso
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RigidifiedSectionCorrespondenceExistsUniqueNonva
import Definitions.hex_e7.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsMetricDataCmPointComplexEmbedding
import Theorems.hex_1d.hex_e1.Thm_GlobalTheory_AHWeil_tangent_and_weil_of_isAH
import Theorems.hex_5e.hex_4c.Thm_GlobalTheory_CM_LieMetric_exists_unique_isHerm
import Theorems.hex_b3.hex_07.Thm_GlobalTheory_CM_LieMetric_form_eq_pi_mul_hermForm
import Theorems.hex_d1.hex_92.Thm_GlobalTheory_IsVecOver_isTangent
import Theorems.hex_72.hex_8d.Thm_GlobalTheory_KeyFibre_exists_isPolFibre_of_keyPB
import Theorems.hex_22.hex_fe.Thm_GlobalTheory_LamF_gram_stdBasis_posDef_and_hq
import Theorems.hex_6b.hex_59.Thm_GlobalTheory_LamF_isFibreOf_iff_isPolFibre
import Theorems.hex_c8.hex_3f.Thm_GlobalTheory_LamF_lamLen_of_isHerm
import Theorems.hex_35.hex_4b.Thm_GlobalTheory_LamT_CMMetric_exists_fibre
import Theorems.hex_b3.hex_a3.Thm_GlobalTheory_LamT_CMMetric_exists_unif
import Theorems.hex_ba.hex_e3.Thm_GlobalTheory_LamT_CMMetric_form_eq_gram
import Theorems.hex_0d.hex_31.Thm_GlobalTheory_Reg_isTangent_of_isLieComb
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_a1.hex_75.Thm_GlobalTheory_lieComb_baseChange
import Theorems.hex_13.hex_43.Thm_GlobalTheory_thetaUnifAV_all

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.LamCM Formalism.L2.Pj
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.Frames GlobalTheory.LamT
open GlobalTheory GlobalTheory.LamT GlobalTheory.LamT.CMMetric
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l}
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)] (z : CMPt Xo c) (f : ℕ) (La : ℝ), z.Good f La → ∀ (σ : z.K →+* ℂ) (yσ : FrPt Xo c (CAt (σ.comp (algebraMap c.F z.K)))), FrMap (embAlg σ) z.y yσ → ∃ Hm : Matrix (Fin z.Φ.T.g) (Fin z.Φ.T.g) ℂ, Hm.PosDef ∧ z.LamL.n σ = Real.sqrt Hm.det.re ∧ (∀ j, ReciprocityTheory.MultiplicativeHeights.hq Hm (ReciprocityTheory.MultiplicativeHeights.embVec σ (z.U j)) ≤ (La * (z.ℓ j).n σ) ^ 2) ∧ IsMetric yσ (z.Tl.n σ ^ 2) (gramBlock z.e z.U Hm σ) := by
  intro E _ _ _ H Dw l Xo c _ z f La hz σ yσ hy
  obtain ⟨hG, hL, -, hx, hs, hu⟩ := hz
  have hU := GlobalTheory.thetaUnifAV_all
  have hLaw : Out.Laws := GlobalTheory.firstFiveLaws.1
  have hfib : LamF.IsFibreOf z.B.pol z.Φ.key (LamF.gmap z.K) z.m'.φ := hG.2.2.2.1
  have hp : IsPolFibre (algebraMap (𝓞 z.K) z.K) z.B.pol z.Φ.key.P z.m'.φ :=
    (LamF.isFibreOf_iff_isPolFibre _ _ _ _ _ _).1 hfib
  obtain ⟨h, Hh⟩ := (LieMetric.exists_unique_isHerm hU hLaw z.K z.B.pol
    (GenFib.mk z.Φ.key.P z.m'.φ hp z.Φ.key.v z.Φ.key.basis)).1
  obtain ⟨a₁, a₂⟩ := LamF.gram_stdBasis_posDef_and_hq z.K z.Φ.T.g h σ
  obtain ⟨b₁, b₂⟩ := LamF.lamLen_of_isHerm hU hLaw E H l c _ _ f z.obj La hG z.letters hL hp h Hh σ
  refine ⟨h.gram σ (fun i => Pi.single i 1), a₁, b₁, fun j => (a₂ _).trans_le (b₂ j), ?_⟩
  have hpq : 1 ≤ Dw.p + Dw.q := by
    have e : z.Φ.T.g = f * (Dw.p + Dw.q) := hG.2.2.2.2.2.2.2.2.1
    have := z.Φ.g_pos
    rcases Nat.eq_zero_or_pos (Dw.p + Dw.q) with h0 | h0
    · rw [h0] at e; omega
    · exact h0
  have harch : KeyArchAt z.Φ.key z.Tl z.LamL σ := hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 σ
  obtain ⟨y₁, y₂, pm, y₃, y₄, y₅⟩ := hy
  have hb : GlobalTheory.Frames.SecBC σ 1 z.y.x yσ.x z.y.s yσ.s := ⟨pm, y₃, y₄, fun i hi => by
    have e₁ : scal z.y.x 1 i = 1 := by simp only [scal, Out.liftFun, map_one]
    rw [e₁, _root_.one_mul]
    exact y₅ i hi⟩
  obtain ⟨Φ', ht, hK, hc⟩ := exists_fibre σ hx z.Φ z.y.s hs yσ.x yσ.s yσ.gen y₁ hb hpq
  obtain ⟨u, Hm, χ, θ, Fd, hA, hR, hF, hD, hN⟩ := exists_unif harch Φ'.key hK
  obtain ⟨ψ, e, hψ, hv⟩ := KeyFibre.exists_isPolFibre_of_keyPB _ _ σ _ _ hK
  obtain ⟨-, -, -, -, t1, -, -⟩ := AHWeil.tangent_and_weil_of_isAH hU Φ'.key.P _ u Hm χ hA
  have key : ∀ (b : E →+* ℂ) (i : Fin (Dw.mult b)), ∃ (w₀ : epsR z.K ⟶ z.Φ.T.t.G) (w : epsR ℂ ⟶ Φ'.key.P.A)
      (W : Fin Φ'.key.P.g → ℂ), IsLieComb (z.U (z.e ⟨b, i⟩)) z.Φ.v w₀ ∧ IsVecOver σ ψ w₀ w ∧
      w.left ≫ Φ'.m.φ = yσ.u b i ∧ u.IsDiff W w := fun b i => by
    obtain ⟨w₀, l₀, c₀⟩ := hL.2.2.1 (z.e ⟨b, i⟩)
    obtain ⟨w₁, l₁, c₁⟩ := hu b i
    have e₀ : w₀ = w₁ := by
      refine Over.OverMorphism.ext (z.m'.cart.1.hom_ext ?_ ((Over.w _).trans (Over.w w₁).symm))
      unfold LamF.LamLetters.IsLetter at l₀ l₁
      cases hs : z.src (z.e ⟨b, i⟩) with
      | inl q =>
        simp only [hs] at l₀ l₁
        exact l₀.trans l₁.symm
      | inr q =>
        simp only [hs] at l₀ l₁
        exact l₀.trans l₁.symm
    subst e₀
    obtain ⟨w, hw, hw'⟩ := hc e _ w₀ c₀
    have ho : IsVecOver σ ψ w₀ w :=
      (lieComb_baseChange z.K ℂ σ _ _ ψ hψ.2.1 _ z.Φ.v w₀ _ _ w (fun j => hv (j.cast e.symm)) c₀).2 hw
    obtain ⟨W, hW, -⟩ := t1 w (ho.isTangent hψ.2.1 (Reg.isTangent_of_isLieComb z.Φ.basis.1 c₀))
    refine ⟨w₀, w, W, c₀, ho, hw'.trans ?_, hW⟩
    rw [y₂, c₁]
    rfl
  choose w₀ w W k₁ k₂ k₃ k₄ using key
  refine ⟨Φ', u, Hm, χ, θ, Fd, w, W, ht, hA, hR, hF, hD, hN, fun b i => ⟨k₃ b i, k₄ b i⟩, fun b i k => ?_⟩
  refine (form_eq_gram h σ _ _).trans ?_
  exact LieMetric.form_eq_pi_mul_hermForm hU hLaw z.K z.B.pol _ h Hh σ Φ'.key.P ψ u Hm χ hψ hA _ _ _ _ _ _ _ _
    (k₁ b i) (k₁ b k) (k₂ b i) (k₂ b k) (k₄ b i) (k₄ b k)
