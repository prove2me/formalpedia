-- Prove2me | solution 1 for GlobalTheory.NormalUnique.thetaFrame_value_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:21:12.892282+00:00
-- url     : https://prove2.me/submissions/583f6d11-a4a5-4a48-9d8d-1d1050af85d3

import Mathlib
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_2b.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_GenMain
import Definitions.hex_d5.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaLawSymplecticNormalForm
import Definitions.hex_5c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsEqCexpQuadraticOfEquivalentFactors
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CharEqOfThetaCharEqMul
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_43.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HolomorphicUniformizationTangentUnimodularRiemann
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_71.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueIndependentNormalForm
import Theorems.hex_ca.hex_33.Thm_GlobalTheory_NormalUnique_pow_eight_eq
import Theorems.hex_bb.hex_02.Thm_GlobalTheory_NormalUnique_exists_frame_ratio
import Theorems.hex_ed.hex_5f.Thm_GlobalTheory_AnyUnif_tangent_and_unimodular
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_a8.hex_b5.Thm_GlobalTheory_HomLinear_exists_linear_of_isMonHom
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
open GlobalTheory GlobalTheory.NormalUnique
namespace GlobalTheory.NormalUnique
theorem _root_.solution : ThetaUnifAV → Key.Chi.InversionStatement → ∀ (x : KeyIn ℂ) (t t' : ℂ), (∃ (τ M : Matrix (Fin x.P.g) (Fin x.P.g) ℂ) (a b : Fin x.P.g → ℂ) (c : ℂ), charHalf _ a b ∧ c ≠ 0 ∧ NormalAt x τ M a b c ∧ t = M.det ^ 4 / c ^ 8) → (∃ (τ M : Matrix (Fin x.P.g) (Fin x.P.g) ℂ) (a b : Fin x.P.g → ℂ) (c : ℂ), charHalf _ a b ∧ c ≠ 0 ∧ NormalAt x τ M a b c ∧ t' = M.det ^ 4 / c ^ 8) → t = t' := by
  rintro hU hI x t t' ⟨τ, M, a, b, c, hab, hc, ⟨u, hs, hp, hΛ, hrig, hfn, hv⟩, rfl⟩
    ⟨τ', M', a', b', c', hab', hc', ⟨u', hs', hp', hΛ', hrig', hfn', hv'⟩, rfl⟩
  obtain ⟨h1, h2, -⟩ := AnyUnif.tangent_and_unimodular hU x.P u
  obtain ⟨φ, hφ, hl, hd, -⟩ := HomLinear.exists_linear_of_isMonHom x.P.A x.P.A x.P.isAb x.P.isAb x.P.L x.P.L
    x.P.g x.P.g u' u h1 h2 (𝟙 x.P.A) inferInstance
  simp only [Category.comp_id] at hφ hd
  obtain ⟨e, he, he0, he1, hθ⟩ := exists_frame_ratio x.P.isLB u u' φ hφ
  obtain ⟨j, hj, hcc⟩ := pow_eight_eq hI ⟨hs, hp⟩ ⟨hs', hp'⟩ φ
    (fun m n => (hΛ _).1 (hl _ ((hΛ' _).2 ⟨m, n, rfl⟩))) hab hab' hc hc' he he0 (he1 _ hrig hrig')
    (hθ _ _ _ hfn hfn')
  have hM : M = M' * j := by
    ext i k
    have e1 := (h1 _ (x.basis.1 i)).unique (hv i) (hd _ _ (x.basis.1 i) (hv' i)).2
    rw [map_smul, hj, Matrix.mulVec_transpose] at e1
    exact congrFun (smul_right_injective _ (inv_ne_zero Complex.two_pi_I_ne_zero) e1) k
  have hj0 : j.det ≠ 0 := fun h => pow_ne_zero 8 hc (by rw [hcc, h]; simp)
  rw [hM, Matrix.det_mul, hcc]
  field_simp
end GlobalTheory.NormalUnique
