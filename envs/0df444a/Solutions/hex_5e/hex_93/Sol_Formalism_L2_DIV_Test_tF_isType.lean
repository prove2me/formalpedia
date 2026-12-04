-- Prove2me | solution 1 for Formalism.L2.DIV.Test.tF_isType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:02:37.88192+00:00
-- url     : https://prove2.me/submissions/0efa8a6c-dccb-4778-8944-4143e1f65ecf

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
import Theorems.hex_8f.hex_15.Thm_Formalism_L2_DIV_Test_tB_eigAt
import Theorems.hex_2a.hex_35.Thm_Formalism_L2_DIV_Test_tB_hasRes
import Theorems.hex_16.hex_fd.Thm_Formalism_L2_DIV_Test_tB_mem_ixFin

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
theorem _root_.solution (f : (Unit → ℚ[X]) → Unit → ℚ[X]) (hf : f (fun _ => 1) = fun _ => 1) :
    eigSum tB.op (tF.IsType tB f) = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← tB_eigAt]
  have hx : tF.IsType tB f x0 := by
    unfold DefFam.IsType
    refine ⟨fun _ => 1, (tB_mem_ixFin _).mpr rfl, ?_⟩
    rw [hf]
    exact tB_hasRes
  exact eigAt_le_eigSum hx
end Formalism.L2.DIV.Test
