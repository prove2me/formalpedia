-- Prove2me | solution 1 for GlobalTheory.MumLevel.exists_galois_root
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T17:24:05.692893+00:00
-- url     : https://prove2.me/submissions/fe9a3645-1dd7-43b7-b307-717aa164dbb2

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_82.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelAfterExt
import Definitions.hex_2d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinExtIntegralClosure
import Definitions.hex_54.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelStructureOfWeilPairing
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_bc.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemGenusOne
import Definitions.hex_77.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformizationLawsAndExpansionStatements
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_18.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticLevelAfterFiniteExtensionBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.MumLevel
theorem _root_.solution (K K' : Type) [Field K] [CharZero K] [Field K'] [Algebra K K'] [FiniteDimensional K K']
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E) (_ : IsGalois K E) (j : K' →ₐ[K] E) (ζ : E),
      IsPrimitiveRoot ζ m := by
  have hm' : 0 < m := hm
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K K'
  have hαi : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  set f : Polynomial K := minpoly K α * Polynomial.cyclotomic m K with hf
  have hf0 : f ≠ 0 := mul_ne_zero (minpoly.ne_zero hαi) (Polynomial.cyclotomic_ne_zero m K)
  have hspl : (f.map (algebraMap K f.SplittingField)).Splits := Polynomial.SplittingField.splits f
  have hspl1 : ((minpoly K α).map (algebraMap K f.SplittingField)).Splits :=
    hspl.of_dvd (Polynomial.map_ne_zero hf0) (Polynomial.map_dvd _ (dvd_mul_right _ _))
  have hspl2 : ((Polynomial.cyclotomic m K).map (algebraMap K f.SplittingField)).Splits :=
    hspl.of_dvd (Polynomial.map_ne_zero hf0) (Polynomial.map_dvd _ (dvd_mul_left _ _))
  obtain ⟨x, hx⟩ := hspl1.exists_eval_eq_zero (by
    rw [Polynomial.degree_map]; exact (minpoly.degree_pos hαi).ne')
  obtain ⟨z, hz⟩ := hspl2.exists_eval_eq_zero (by
    rw [Polynomial.degree_map]; exact (Polynomial.degree_cyclotomic_pos m K hm').ne')
  have hxr : x ∈ (minpoly K α).aroots f.SplittingField := by
    rw [Polynomial.mem_aroots]
    exact ⟨minpoly.ne_zero hαi, by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hx]⟩
  let φ : (IntermediateField.adjoin K {α}) →ₐ[K] f.SplittingField := (IntermediateField.algHomAdjoinIntegralEquiv K hαi).symm ⟨x, hxr⟩
  let ψ : K' →ₐ[K] f.SplittingField :=
    φ.comp (((IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv).symm : K' ≃ₐ[K] (IntermediateField.adjoin K {α})).toAlgHom
  haveI : CharZero f.SplittingField := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective K _)
  have hzr : IsPrimitiveRoot z m := by
    rw [Polynomial.map_cyclotomic] at hz
    exact (Polynomial.isRoot_cyclotomic_iff_charZero hm').mp hz
  haveI : IsGalois K f.SplittingField := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  exact ⟨f.SplittingField, inferInstance, inferInstance, inferInstance, inferInstance, ψ, z, hzr⟩
