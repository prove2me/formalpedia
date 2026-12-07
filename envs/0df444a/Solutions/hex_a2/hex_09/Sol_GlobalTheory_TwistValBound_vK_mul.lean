-- Prove2me | solution 1 for GlobalTheory.TwistValBound.vK_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:29:50.057896+00:00
-- url     : https://prove2.me/submissions/d249c32c-17f2-4a70-987d-8cdf74a805cd

import Mathlib
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SizeAt
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TieTest
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_0f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NuHTwisted
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_ff.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedThetaValueValuationLeDivSq
import Theorems.hex_3a.hex_1e.Thm_GlobalTheory_TwistValBound_ordK_mul
import Theorems.hex_ea.hex_3c.Thm_GlobalTheory_TwistValBound_vK_eq
import Theorems.hex_2d.hex_84.Thm_Formalism_MainNotions_G_Joints_vK_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.SqTop NumberField IsDedekindDomain
open GlobalTheory.FunObj.SqNum (nuH halfRank IsTor)
open GlobalTheory.CMVal GlobalTheory.HeckeGal
noncomputable section
open GlobalTheory GlobalTheory.TwistValBound
variable (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {R}
namespace GlobalTheory.TwistValBound
theorem _root_.solution (l : ℕ) {x y : FractionRing R} (hx : x ≠ 0) (hy : y ≠ 0) :
    BlochKatoReduction.Gen.vK R l (x * y) = BlochKatoReduction.Gen.vK R l x + BlochKatoReduction.Gen.vK R l y := by
  rw [vK_eq, vK_eq, vK_eq, ordK_mul x y hx hy]
  push_cast
  ring
end GlobalTheory.TwistValBound
