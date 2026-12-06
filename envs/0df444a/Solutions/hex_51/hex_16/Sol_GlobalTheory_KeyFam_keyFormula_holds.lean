-- Prove2me | solution 1 for GlobalTheory.KeyFam.keyFormula_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:44:43.254674+00:00
-- url     : https://prove2.me/submissions/8ca6e511-b6c0-42e8-9f6b-9605fa8bf195

import Mathlib
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_LevBasis
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_1b.hex_94.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KeyFormulaOfConnFam
import Definitions.hex_37.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ConnFamHolds
import Definitions.hex_a7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExactKeyFormulaProof
import Theorems.hex_2c.hex_12.Thm_GlobalTheory_KeyFam_PolFamPf_exists_affine
import Theorems.hex_38.hex_8e.Thm_GlobalTheory_KeyFam_PolFamPf_exists_lift_point
import Theorems.hex_8a.hex_e7.Thm_GlobalTheory_KeyFam_PolFamPf_exists_polPB
import Theorems.hex_f4.hex_e6.Thm_GlobalTheory_KeyFam_PolFamPf_exists_translate
import Theorems.hex_1b.hex_88.Thm_GlobalTheory_KeyFam_PolFamPf_polPB_cancel
import Theorems.hex_a6.hex_37.Thm_GlobalTheory_KeyFam_PolFamPf_spMap_inj
import Theorems.hex_bc.hex_63.Thm_GlobalTheory_KeyFam_connFam_of_polFam
import Theorems.hex_2f.hex_82.Thm_GlobalTheory_KeyFam_exists_perLev
import Theorems.hex_d1.hex_82.Thm_GlobalTheory_KeyFam_exists_point_of_perLev
import Theorems.hex_4d.hex_2d.Thm_GlobalTheory_KeyFam_sqOf_calculus
import Theorems.hex_29.hex_77.Thm_GlobalTheory_KeyPow_keyIn_baseChange
import Theorems.hex_fc.hex_db.Thm_GlobalTheory_SiegelFamilyNumberField_exists_sFam_numberField
import Theorems.hex_c4.hex_64.Thm_GlobalTheory_T_exists_numberField_point_siegelFamily_knownValue
import Theorems.hex_7c.hex_93.Thm_GlobalTheory_T_exists_symmetric_sqrt_principal_siegel_finite_etale
import Theorems.hex_f0.hex_41.Thm_GlobalTheory_T_geom_integral_of_etale_faithfully_flat_cover
import Theorems.hex_5d.hex_38.Thm_GlobalTheory_T_lift_idempotent_eq_of_sameComplexComponent
import Theorems.hex_65.hex_94.Thm_GlobalTheory_T_potentiallyKnown_of_same_lambdaBundle
import Theorems.hex_c2.hex_76.Thm_GlobalTheory_T_siegelFamily_standard_level_points_same_component
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_7f.hex_8f.Thm_GlobalTheory_keyFormula_of_connFam
import Theorems.hex_12.hex_b9.Thm_GlobalTheory_keyPB_trans
import Theorems.hex_22.hex_00.Thm_GlobalTheory_thetaUnifAV_closed
import Theorems.hex_25.hex_8f.Thm_GlobalTheory_torusAlgebraic_holds
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_siegelFamily_over_numberField : Out.Laws → Out.Laws2 → ThetaUnifAV → ∀ h : ℕ, 1 ≤ h → ∃ (k : ℕ) (K : Type) (_ : Field K) (_ : NumberField K) (ζ : K) (σ : K →+* ℂ), 3 ≤ k ∧ Odd k ∧ σ ζ = Complex.exp (-(2 * Real.pi * Complex.I) / k) ∧ Nonempty (SFam h k ζ) := by
  first | exact @GlobalTheory.SiegelFamilyNumberField.exists_sFam_numberField | exact GlobalTheory.SiegelFamilyNumberField.exists_sFam_numberField | (intros; apply GlobalTheory.SiegelFamilyNumberField.exists_sFam_numberField <;> assumption)
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
open GlobalTheory.KeyFam.PolFamPf
theorem GlobalTheory.KeyFam.polFam : Out.Laws → Out.Laws2 → ThetaUnifAV → GlobalTheory.TorusAlgebraic → PolFam := by
  intro hL hL2 hU hA P hg
  obtain ⟨k, K, _, _, ζ, σ, hk, ho, hζ, ⟨F⟩⟩ := GlobalTheory.T.exists_siegelFamily_over_numberField hL hL2 hU P.g hg
  obtain ⟨τ, lev, hper⟩ := exists_perLev hU P P.g k rfl
  obtain ⟨p, χ, hp, hP, hlev⟩ := exists_point_of_perLev hL P.g k K ζ σ F hg hk ho hζ P τ lev hper
  obtain ⟨K₁, _, _, j₁, σ₁, y, q, χy, τ', hσ, hq, hy, hyq, hpt⟩ :=
    GlobalTheory.T.exists_numberField_point_siegelFamily_knownValue hL hU P.g k K ζ σ F hg hk ho hζ inferInstance
  have hq' : (spMap σ₁ ≫ q) ≫ F.s = spMap σ := by rw [Category.assoc, hq, ← spMap_comp, hσ]
  have hc := GlobalTheory.T.siegelFamily_standard_level_points_same_component hL hL2 hU hA P.g k K ζ σ F hg hk ho hζ τ τ' p _ hp hq' ⟨P, lev, χ, hper, hP, hlev⟩ hpt
  obtain ⟨R, _, i, a, p', q', hi, ha, rfl, rfl⟩ := exists_affine F.s F.qproj p q
  letI := σ.toAlgebra
  letI := j₁.toAlgebra
  letI := a.toAlgebra
  have hp' : p'.comp a = σ := spMap_inj (by rw [spMap_comp, ← ha, ← hp, Category.assoc])
  have hq'' : q'.comp a = j₁ := spMap_inj (by rw [spMap_comp, ← ha, ← hq, Category.assoc])
  let pA : R →ₐ[K] ℂ := { p' with commutes' := fun r => DFunLike.congr_fun hp' r }
  let qA : R →ₐ[K] K₁ := { q' with commutes' := fun r => DFunLike.congr_fun hq'' r }
  let σA : K₁ →ₐ[K] ℂ := { σ₁ with commutes' := fun r => DFunLike.congr_fun hσ r }
  have hsm : Smooth F.s := by
    have := F.smooth
    exact SmoothOfRelativeDimension.smooth (P.g * (P.g + 1) / 2) F.s
  have hid := GlobalTheory.T.lift_idempotent_eq_of_sameComplexComponent K F.X F.s R i pA (σA.comp qA) hsm hi ha (by
    have e : spMap (σA.comp qA).toRingHom ≫ i = spMap σ₁ ≫ spMap q' ≫ i := by
      rw [← Category.assoc, ← spMap_comp]; rfl
    rw [e]; exact hc)
  haveI : Algebra.Smooth K R := by
    have : Smooth (spMap a) := ha ▸ inferInstance
    exact RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 this)
  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  letI : Algebra ℚ R := (a.comp (algebraMap ℚ K)).toAlgebra
  have hu : IsUnit ζ := by
    refine isUnit_iff_ne_zero.2 fun h0 => ?_
    rw [h0, map_zero] at hζ
    exact Complex.exp_ne_zero _ hζ.symm
  obtain ⟨R₁, _, _, Q, φ, ⟨c₁, c₂, c₃⟩, hQ, hT⟩ := GlobalTheory.T.exists_symmetric_sqrt_principal_siegel_finite_etale hL P.g k K ζ R F.X F.s F.univ i (by omega) hu F.princ
  obtain ⟨p₁, hp₁⟩ := exists_lift_point (R₁ := R₁) p'
  obtain ⟨Q', φ', ψ, hQ', hψ⟩ := exists_translate hL F.univ _ Q φ hQ hT (spMap p₁) P χ (by
    rw [← Category.assoc, ← spMap_comp, hp₁]; exact hP)
  letI : Algebra K R₁ := ((algebraMap R R₁).comp a).toAlgebra
  haveI : IsScalarTower K R R₁ := IsScalarTower.of_algebraMap_eq' rfl
  let p₁A : R₁ →ₐ[K] ℂ :=
    { p₁ with commutes' := fun r => (DFunLike.congr_fun hp₁ (a r)).trans (DFunLike.congr_fun hp' r) }
  have hpp : p₁A.comp (IsScalarTower.toAlgHom K R R₁) = pA := AlgHom.ext fun r => DFunLike.congr_fun hp₁ r
  obtain ⟨k', _, _, S, _, _, j, s, s₀, ii, hS, hs, hs₀⟩ :=
    GlobalTheory.T.geom_integral_of_etale_faithfully_flat_cover K R R₁ K₁ σA p₁A qA ⟨c₁, c₂, c₃⟩ (by rw [hpp]; exact hid)
  obtain ⟨Q'', π, hπ⟩ := exists_polPB hL.polBaseChange (spMap j) Q'
  obtain ⟨ψ', hψ'⟩ := polPB_cancel (g := spMap s) hπ (by
    rw [← spMap_comp, hs]; exact hψ)
  refine ⟨k', inferInstance, inferInstance, S, inferInstance, inferInstance, Q'', s, s₀, ψ', hS, hψ',
    fun P₀ φ₀ h₀ => ?_⟩
  have a₁ := (sqOf_calculus _ k K ζ F.X _ _ F.s F.univ _).1 _ _ _ _ _
    ((sqOf_calculus _ k K ζ F.X _ _ F.s F.univ _).1 _ _ _ _ _ hQ' hπ) h₀
  obtain ⟨y', hy'⟩ := keyIn_baseChange hL.polBaseChange K₁ k' y ii
  have hk' : Known k' y' := by
    obtain ⟨t₀, ht₀⟩ := hy
    exact ⟨ii t₀, fun e x hx => ht₀ (e.comp ii) x (keyPB_trans _ _ _ y y' x ii e hy' hx)⟩
  obtain ⟨β, -, w, hβg, -, hβ, hw, -⟩ := hy'
  have a₂ := (sqOf_calculus _ k K ζ F.X _ _ F.s F.univ _).1 _ _ _ _ _ hyq (⟨hβ, hβg, w, hw⟩ : PolPB y'.P y.P _ β)
  have e : spMap s₀.toRingHom ≫ spMap j ≫ spMap (algebraMap R R₁) ≫ i = spMap ii ≫ spMap q' ≫ i := by
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← spMap_comp, ← spMap_comp, ← spMap_comp, hs₀,
      spMap_comp, Category.assoc]
  rw [e] at a₁
  obtain ⟨ε, hε, -, hl⟩ := (sqOf_calculus _ k K ζ F.X _ (Sp k') F.s F.univ _).2.1 _ _ _ _ a₂ a₁
  exact GlobalTheory.T.potentiallyKnown_of_same_lambdaBundle hL hU k' y' P₀ ε hε hl hk'
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
open GlobalTheory GlobalTheory.KeyFam
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
attribute [local instance] Over.cartesianMonoidalCategory
theorem solution : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.KeyFormula := by
  exact _root_.GlobalTheory.keyFormula_of_connFam
    (_root_.GlobalTheory.KeyFam.connFam_of_polFam _root_.GlobalTheory.abelianSchemeLaws_all.1
      _root_.GlobalTheory.abelianSchemeLaws_all.2
      (_root_.GlobalTheory.KeyFam.polFam _root_.GlobalTheory.abelianSchemeLaws_all.1 _root_.GlobalTheory.abelianSchemeLaws_all.2
        _root_.GlobalTheory.thetaUnifAV_closed _root_.GlobalTheory.torusAlgebraic_holds))
