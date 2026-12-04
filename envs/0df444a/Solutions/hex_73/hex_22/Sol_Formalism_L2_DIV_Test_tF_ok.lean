-- Prove2me | solution 1 for Formalism.L2.DIV.Test.tF_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:43:55.880457+00:00
-- url     : https://prove2.me/submissions/a133ac72-ea5e-487d-8918-cb4eeb8ae820

import Mathlib
import Definitions.hex_ee.hex_78.Def_Formalism_LocalToGlobal_Divisibility_RowLat
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_47.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LocBasis
import Definitions.hex_c0.hex_97.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjTransposeEqOfPosDef
import Definitions.hex_8c.hex_29.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionLemmaFirst
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Theorems.hex_d9.hex_3f.Thm_Formalism_L2_DIV_Test_tB_ok
import Theorems.hex_07.hex_12.Thm_Formalism_L2_DIV_Test_tX_irr
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_98.hex_1f.Thm_Formalism_L2_DIV_Test_rat_isConjAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Test
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.Col Formalism.L2.NCov
namespace Formalism.L2.DIV.Test
theorem _root_.solution : tF.Ok 1 where
  conj := rat_isConjAt _
  tup_fin := inferInstance
  irr := tX_irr
  what₂ _ := tB_ok
  lifts _ _ := tB_ok
end Formalism.L2.DIV.Test
