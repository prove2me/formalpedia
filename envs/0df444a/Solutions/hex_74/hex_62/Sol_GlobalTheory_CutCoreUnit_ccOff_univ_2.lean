-- Prove2me | solution 2 for GlobalTheory.CutCoreUnit.ccOff_univ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:16:23.700125+00:00
-- url     : https://prove2.me/submissions/69e34cb6-71e6-4968-9b14-547a341f6038

import Mathlib
import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_85.hex_83.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentChoiceDepthZero
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthQuotEqZeroIff
import Definitions.hex_1b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientCocycleSpansLeContinuousCocyclesStatement
import Definitions.hex_c2.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthHeckeValueIdealLeDeterminantBoundStatement
import Definitions.hex_53.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCutCoboundaryModuleLeUnitDeltaStatement
import Definitions.hex_ff.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCocyclesAboveEllInCutUnitDeltaStatement
import Definitions.hex_5b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCocycleBlockLengthLeOfQuadraticRelationStatement
import Definitions.hex_33.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaRestrictionPolynomialConditionSecondFormStatement
import Definitions.hex_4f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlobalCongruenceCountOfRootDifferenceUnit
import Theorems.hex_f5.hex_bf.Thm_GlobalTheory_Cut_Check_ccOff_univ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut Module
noncomputable section
open GlobalTheory GlobalTheory.CutCoreUnit
variable {D : D7} (i : D.nd.Loc)
theorem solution (π : D.nd.X i) : ccOff i Set.univ π = ccAt (D.nd.T i) (D.nd.Z i) π := by 
  simp only [ccOff, ccAt, Ideal.map, Set.mem_univ, forall_true_left]
  congr 1
  ext a
  simp only [Set.mem_setOf_eq, Set.mem_image, SetLike.mem_coe, ccIdeal, RingHom.mem_ker,
    RingHom.pi_apply, RingHom.comp_apply, Pi.evalRingHom_apply, Subring.coe_subtype,
    funext_iff, Pi.zero_apply, Subtype.forall, Subtype.exists]
  constructor
  · rintro ⟨f, hf, hz, rfl⟩
    exact ⟨f, hf, hz, rfl⟩
  · rintro ⟨f, hf, hz, rfl⟩
    exact ⟨f, hf, hz, rfl⟩
