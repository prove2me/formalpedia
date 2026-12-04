-- Prove2me | solution 1 for GlobalTheory.CondTieChoice.normVal_unit_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:19:49.169479+00:00
-- url     : https://prove2.me/submissions/75a0def7-9f03-4945-8d1a-b5c1d926c1be

import Mathlib
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_3c.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_VKEqOfFrac
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_d5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemZpowersOfTameGen
import Definitions.hex_c7.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConductorRootSubOneLengthLeTameValue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open GlobalTheory GlobalTheory.CondTieChoice
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
namespace GlobalTheory.CondTieChoice
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (l : ℕ) (v : Rˣ) (x : R) :
    Formalism.MainNotions.BlochKatoReduction.Gen.nval R l ((v : R) * x) = Formalism.MainNotions.BlochKatoReduction.Gen.nval R l x := by
  unfold Formalism.MainNotions.BlochKatoReduction.Gen.nval
  rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_eq_zero_of_unit, zero_add]
end GlobalTheory.CondTieChoice
