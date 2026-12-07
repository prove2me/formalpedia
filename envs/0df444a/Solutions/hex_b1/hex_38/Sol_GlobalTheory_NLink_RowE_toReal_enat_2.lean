-- Prove2me | solution 2 for GlobalTheory.NLink.RowE.toReal_enat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T02:16:16.933226+00:00
-- url     : https://prove2.me/submissions/8499ca56-461b-4f28-baed-5c0c14c45b2a

import Mathlib
import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_4e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TieConclusion
import Definitions.hex_44.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameDescentConditionsEveryLocalisation
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_90.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBoundZeroAtLargePrimesOfCongruenceBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.NLink GlobalTheory.NLink.RowE
open GlobalTheory.IndefiniteRowSideFullHecke
theorem solution (a : ℕ∞) : ((a : ℝ≥0∞)).toReal = (a.toNat : ℝ) := by 
  cases a <;> simp
