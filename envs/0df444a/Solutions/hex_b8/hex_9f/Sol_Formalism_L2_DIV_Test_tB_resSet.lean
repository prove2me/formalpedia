-- Prove2me | solution 1 for Formalism.L2.DIV.Test.tB_resSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:47:14.673332+00:00
-- url     : https://prove2.me/submissions/37d04cb4-2c1c-4d2a-bbf5-90cb660157d8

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
import Theorems.hex_fd.hex_32.Thm_Formalism_L2_DIV_BlockDat_good_part_coordinates_bot
import Theorems.hex_99.hex_87.Thm_Formalism_L2_DIV_Test_tB_partF
import Theorems.hex_1b.hex_3d.Thm_Formalism_L2_DIV_Test_example_good_coordinates_top
import Theorems.hex_dd.hex_bb.Thm_Formalism_L2_DIV_Test_tB_res_eq
import Theorems.hex_2b.hex_01.Thm_Formalism_L2_DIV_Test_reg_V0dim_pos_lvl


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
theorem _root_.solution : tB.resSet tX = {fun _ => 1} := by
  ext Sg
  rw [Set.mem_singleton_iff]
  constructor
  · intro h
    refine tB_res_eq fun h0 => h.2 ?_
    rw [h0, BlockDat.good_part_coordinates_bot]
  · rintro rfl
    refine ⟨fun _ _ => rfl, ?_⟩
    show tB.inV0 _ (tB.partF fun _ => 1) ≠ ⊥
    rw [tB_partF, example_good_coordinates_top]
    have hpos : 0 < tB.nV (Lvl.full tX) := reg_V0dim_pos_lvl ℚ G3 ⊥
    have : Nonempty (Fin (tB.nV (Lvl.full tX))) := ⟨⟨0, hpos⟩⟩
    exact top_ne_bot
end Formalism.L2.DIV.Test
