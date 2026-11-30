-- Prove2me | solution 1 for D1Bound5.PairGraphPrepared40.indexed_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:52:01.887351+00:00
-- url     : https://prove2.me/submissions/66d4cd39-0c51-49d6-b21a-38caef179eed

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_2b.hex_5e.Def_D1Bound5_PairClosureIndexedWitness_Definitions
import Definitions.hex_94.hex_eb.Def_D1Bound5_PairClosureWitness_Definitions
import Definitions.hex_9d.hex_35.Def_D1Bound5_SmallPairGraphInputs40_Definitions_001
import Definitions.hex_fd.hex_2a.Def_D1Bound5_SmallPairGraphWitnessData40_Definitions_001
import Definitions.hex_ad.hex_cf.Def_D1Bound5_SmallPairGraphWitnessData40_Definitions_003
import Theorems.hex_38.hex_be.Thm_D1Bound5_PairGraphPrepared40_indexed_chunk00_checked
import Theorems.hex_a5.hex_c5.Thm_D1Bound5_PairGraphPrepared40_indexed_chunk01_checked
import Theorems.hex_2f.hex_fe.Thm_D1Bound5_PairGraphPrepared40_indexed_chunk02_checked
import Theorems.hex_77.hex_e3.Thm_D1Bound5_PairGraphPrepared40_indexed_chunk03_checked
import Theorems.hex_64.hex_59.Thm_D1Bound5_PairGraphPrepared40_indexed_chunk04_checked
import Theorems.hex_d3.hex_0f.Thm_D1Bound5_PairGraphPrepared40_indexed_chunk05_checked
import Theorems.hex_9a.hex_76.Thm_D1Bound5_PairGraphPrepared40_indexed_coverage_checked
import Theorems.hex_30.hex_35.Thm_D1Bound5_pairClosureIndexedWitnessBool_of_checked_parts
import Theorems.hex_db.hex_0e.Thm_D1Bound5_pairIndexedWitnessesCheckedBool_of_prefix_drop

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open PairGraphPrepared40

theorem _root_.solution :
    pairClosureIndexedWitnessBool smallPairA_40 smallPairB_40 anchorRoot
      (10^1100) smallPairClosure_40 witnesses destinations = true := by
  apply pairClosureIndexedWitnessBool_of_checked_parts
    smallPairA_40 smallPairB_40 anchorRoot (10^1100) smallPairClosure_40
    witnesses destinations indexed_coverage_checked
  have h006 : pairIndexedWitnessesCheckedBool smallPairA_40 smallPairB_40 anchorRoot
      (10^1100) smallPairClosure_40 (witnesses.drop 719) (destinations.drop 719) = true := by
    rfl
  have h005 : pairIndexedWitnessesCheckedBool smallPairA_40 smallPairB_40 anchorRoot
      (10^1100) smallPairClosure_40 (witnesses.drop 640)
      (destinations.drop 640) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_40 smallPairB_40 anchorRoot (10^1100) smallPairClosure_40 79
      (witnesses.drop 640) (destinations.drop 640)
      indexed_chunk05_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h006
  have h004 : pairIndexedWitnessesCheckedBool smallPairA_40 smallPairB_40 anchorRoot
      (10^1100) smallPairClosure_40 (witnesses.drop 512)
      (destinations.drop 512) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_40 smallPairB_40 anchorRoot (10^1100) smallPairClosure_40 128
      (witnesses.drop 512) (destinations.drop 512)
      indexed_chunk04_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h005
  have h003 : pairIndexedWitnessesCheckedBool smallPairA_40 smallPairB_40 anchorRoot
      (10^1100) smallPairClosure_40 (witnesses.drop 384)
      (destinations.drop 384) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_40 smallPairB_40 anchorRoot (10^1100) smallPairClosure_40 128
      (witnesses.drop 384) (destinations.drop 384)
      indexed_chunk03_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h004
  have h002 : pairIndexedWitnessesCheckedBool smallPairA_40 smallPairB_40 anchorRoot
      (10^1100) smallPairClosure_40 (witnesses.drop 256)
      (destinations.drop 256) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_40 smallPairB_40 anchorRoot (10^1100) smallPairClosure_40 128
      (witnesses.drop 256) (destinations.drop 256)
      indexed_chunk02_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h003
  have h001 : pairIndexedWitnessesCheckedBool smallPairA_40 smallPairB_40 anchorRoot
      (10^1100) smallPairClosure_40 (witnesses.drop 128)
      (destinations.drop 128) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_40 smallPairB_40 anchorRoot (10^1100) smallPairClosure_40 128
      (witnesses.drop 128) (destinations.drop 128)
      indexed_chunk01_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h002
  have h000 : pairIndexedWitnessesCheckedBool smallPairA_40 smallPairB_40 anchorRoot
      (10^1100) smallPairClosure_40 (witnesses.drop 0)
      (destinations.drop 0) = true := by
    apply pairIndexedWitnessesCheckedBool_of_prefix_drop
      smallPairA_40 smallPairB_40 anchorRoot (10^1100) smallPairClosure_40 128
      (witnesses.drop 0) (destinations.drop 0)
      indexed_chunk00_checked
    simpa only [List.drop_drop, Nat.reduceAdd] using h001
  simpa only [List.drop_zero] using h000



end D1Bound5
end
