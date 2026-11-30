-- Prove2me | solution 1 for Formalism.MainNotions.WeightDegreeSizes.core_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:07:16.599426+00:00
-- url     : https://prove2.me/submissions/862a9a40-facd-4046-8bba-4a5139cff018

import Mathlib
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_e2.hex_68.Def_Formalism_SharpRestriction_Divisibility_JumpSets
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WeightDegreeSizes
open Formalism.BasicNotions Formalism.BasicNotions.DV
open Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.WeightDegreeSizes
theorem _root_.solution {C1 C2 C3 N S b' a lT La dg : ℝ} (h : |dg - a| ≤ C1 * (b' + S + N)) (hS : 0 ≤ S) (hb : 0 ≤ b')
    (hN : 0 ≤ N) (hLa : 0 ≤ La) (hl0 : 0 ≤ lT) (hl : lT ≤ |C3| * (N * La)) :
    -dg * lT + C2 * (N * (S + b') + N ^ 2) * La ≤ (|C1| * |C3| + |C2|) * (S * N + N ^ 2) * La +
      (-(a * lT) + (|C1| * |C3| + |C2|) * (b' * N) * La) := by
  have hbS : 0 ≤ b' + S + N := add_nonneg (add_nonneg hb hS) hN
  have a1 : -dg ≤ -a + |C1| * (b' + S + N) := by
    have := neg_abs_le (dg - a)
    have := mul_le_mul_of_nonneg_right (le_abs_self C1) hbS
    linarith
  have a2 : -dg * lT ≤ (-a + |C1| * (b' + S + N)) * lT := mul_le_mul_of_nonneg_right a1 hl0
  have a3 : |C1| * (b' + S + N) * lT ≤ |C1| * (b' + S + N) * (|C3| * (N * La)) :=
    mul_le_mul_of_nonneg_left hl (mul_nonneg (abs_nonneg _) hbS)
  have a4 : C2 * ((N * (S + b') + N ^ 2) * La) ≤ |C2| * ((N * (S + b') + N ^ 2) * La) :=
    mul_le_mul_of_nonneg_right (le_abs_self C2) (by positivity)
  have a5 : 0 ≤ |C1| * |C3| * (N ^ 2 * La) := by positivity
  linarith
end Formalism.MainNotions.WeightDegreeSizes
