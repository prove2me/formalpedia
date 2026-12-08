-- Prove2me | solution 1 for GlobalTheory.FinPtsGen.mul_eq_pFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T03:58:18.780809+00:00
-- url     : https://prove2.me/submissions/67d74f67-c73b-4891-8710-ce2979bcaf2f

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_fd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialRatAndSplit
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_c0.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralBasisOfLatticeAtPlaceStable
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_99.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsDvdCoprimeMulPow
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_13.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteUnitaryPointsMemOfLevelAndSplitPlace
import Theorems.hex_1e.hex_93.Thm_GlobalTheory_FinPtsGen_pFin_mul_pInf
import Theorems.hex_a0.hex_da.Thm_GlobalTheory_SplitCharTrivial_finHom_pInf
import Theorems.hex_b6.hex_58.Thm_GlobalTheory_SplitCharTrivial_infHom_pInf
import Theorems.hex_85.hex_2d.Thm_GlobalTheory_UnitarySplit_ga_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MeasureTheory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FinPtsGen
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts IsDedekindDomain NumberField
open GlobalTheory.IdemModTwo GlobalTheory.Member GlobalTheory.UnRep GlobalTheory.UnitarySplit GlobalTheory.SplitCharTrivial
open scoped TensorProduct
variable {D : D7} {V : HSp D} (H : Subgroup (GA D V))
namespace GlobalTheory.FinPtsGen
theorem _root_.solution {γ a : GA D V} (ha : a ∈ GinfC V) (h : γ * a ∈ GfC V) : γ * a = pFin V γ := by
  have hq : pInf V γ * a = 1 := by
    refine ga_ext V ?_ ?_
    · rw [map_mul, infHom_pInf, ← map_mul, map_one]
      exact h
    · rw [map_mul, finHom_pInf, one_mul, map_one]
      exact ha
  calc γ * a = pFin V γ * (pInf V γ * a) := by rw [← mul_assoc, pFin_mul_pInf]
    _ = pFin V γ := by rw [hq, mul_one]
end GlobalTheory.FinPtsGen
