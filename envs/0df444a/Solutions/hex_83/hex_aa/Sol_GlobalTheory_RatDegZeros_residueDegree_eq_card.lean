-- Prove2me | solution 1 for GlobalTheory.RatDegZeros.residueDegree_eq_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:46:57.916839+00:00
-- url     : https://prove2.me/submissions/286993fc-8a14-44be-be86-527cdad425bf

import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_2e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimLeZeroOfSubset
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalSubringGenericPoint
import Definitions.hex_29.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSmoothOfRelativeDimensionSpreadFromGeneric
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_01.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalDegreeEqOrderSum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2d.hex_04.Thm_GlobalTheory_AugCot_map_surjective
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_d6.hex_fc.Thm_GlobalTheory_Retract_isProper
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_77.hex_98.Thm_GlobalTheory_VB_IsProjCurve_isProperCurve
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_26.hex_ed.Thm_GlobalTheory_residueDegree_eq_finrank
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
set_option autoImplicit false
open GlobalTheory GlobalTheory.RatDegZeros
namespace GlobalTheory.RatDegZeros
theorem _root_.solution : ∀ (C : Scheme.{0}) [Algebra ℚ Γ(C, ⊤)], IsProjCurve ℚ C → ∀ y : C, IsClosed ({y} : Set C) → Finite (C.residueField y →+* ℂ) ∧ (strHom ℚ C).residueDegree y = Nat.card (C.residueField y →+* ℂ) := by
  intro C _ hC y hy
  have := hC.isProperCurve.isProper
  have : JacobsonSpace C := LocallyOfFiniteType.jacobsonSpace (strHom ℚ C)
  have h₁ : LocallyOfFiniteType (C.fromSpecResidueField y) :=
    isClosed_singleton_iff_locallyOfFiniteType.mp hy
  generalize strHom ℚ C = f at *
  rw [residueDegree_eq_finrank]
  letI := algebraΓOfHom f
  letI := residueFieldAlgebraOver ℚ y
  have : CharZero (C.residueField y) := algebraRat.charZero _
  have hft : Algebra.FiniteType ℚ (C.residueField y) := by
    have e : C.fromSpecResidueField y ≫ f =
        Spec.map (CommRingCat.ofHom (algebraMap ℚ (C.residueField y))) := by
      obtain ⟨φ, hφ⟩ := Spec.map_surjective (C.fromSpecResidueField y ≫ f)
      rw [← hφ]
      congr 1
      ext1
      exact Subsingleton.elim _ _
    have h : LocallyOfFiniteType (C.fromSpecResidueField y ≫ f) :=
      MorphismProperty.comp_mem @LocallyOfFiniteType _ _ h₁ inferInstance
    rw [e] at h
    exact RingHom.finiteType_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp h)
  have hf : Module.Finite ℚ (C.residueField y) := finite_of_finite_type_of_isJacobsonRing _ _
  have : NumberField (C.residueField y) := { to_finiteDimensional := by convert hf; exact Subsingleton.elim _ _ }
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_eq_fintype_card, NumberField.Embeddings.card]
  congr!
  exact Subsingleton.elim _ _
end GlobalTheory.RatDegZeros
