-- Prove2me | solution 1 for D1Bound5.smallPairGraph_35_excludes_three_full_ring
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T01:33:43.730264+00:00
-- url     : https://prove2.me/submissions/93c1a0a9-3205-455f-bcac-4b94a6951e43

import Init
import Mathlib.Algebra.Order.Ring.Abs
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
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Range
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_9d.hex_7d.Def_D1Bound5_DiskEnumeration_Definitions
import Definitions.hex_59.hex_49.Def_D1Bound5_IsD1Tuple
import Definitions.hex_80.hex_b8.Def_D1Bound5_PairExtensionCore_Definitions
import Definitions.hex_a3.hex_06.Def_D1Bound5_PairSeedDisks_Definitions
import Definitions.hex_31.hex_0e.Def_D1Bound5_SmallPairGraphCheck_Definitions
import Definitions.hex_3f.hex_7f.Def_D1Bound5_SmallPairGraphInputs35_Definitions_001
import Definitions.hex_31.hex_3c.Def_D1Bound5_SmallPairGraphInputs35_Definitions_002
import Definitions.hex_00.hex_88.Def_D1Bound5_SmallPairGraphInputs35_Definitions_003
import Definitions.hex_68.hex_9e.Def_D1Bound5_SmallPairGraphInputs35_Definitions_004
import Definitions.hex_7b.hex_e7.Def_D1Bound5_SmallPairSieve_1_2_Definitions
import Definitions.hex_23.hex_fb.Def_D1Bound5_SquareTest_Definitions
import Theorems.hex_aa.hex_97.Thm_D1Bound5_PairLightPrepared35_left_checked
import Theorems.hex_5c.hex_ca.Thm_D1Bound5_PairLightPrepared35_right_checked
import Theorems.hex_9c.hex_06.Thm_D1Bound5_QuadInt_hasSquareRoot_iff
import Theorems.hex_49.hex_a5.Thm_D1Bound5_pairGraphTriangleFreeBool_of_split
import Theorems.hex_68.hex_15.Thm_D1Bound5_seedRootDisk_1_2_eq
import Theorems.hex_cf.hex_cc.Thm_D1Bound5_smallPairClosure_35_checked
import Theorems.hex_c1.hex_c7.Thm_D1Bound5_smallPairFilter_35_checked
import Theorems.hex_b9.hex_7d.Thm_D1Bound5_smallPairSeeds_35_checked
import Theorems.hex_7b.hex_02.Thm_D1Bound5_smallPairSieve_1_2_valid
import Theorems.hex_3d.hex_5c.Thm_D1Bound5_small_pair_graph_excludes_three_full_ring

section
namespace D1Bound5
set_option maxRecDepth 100000

theorem smallPairNoTriangle_35_checked :
    pairGraphTriangleFreeBool smallPairSieve_1_2 smallPairLarge_35 = true :=
  pairGraphTriangleFreeBool_of_split smallPairSieve_1_2 smallPairLarge_35 PairGraphPrepared35.colors
    PairLightPrepared35.left_checked PairLightPrepared35.right_checked

end D1Bound5
end
section
open scoped NumberField
open Module

namespace D1Bound5
open QuadInt

/-- Complete large-extension triangle exclusion for pair-table row 35. -/
theorem _root_.solution
    {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (hK : finrank ℚ K = 2) (phi : K →+* ℂ)
    (e : QuadInt 1 2 ≃+* 𝓞 K) (t : Fin 3 → QuadInt 1 2)
    (ht : IsD1Tuple t)
    (hpair : ∀ i, PairExtension smallPairA_35 smallPairB_35 (t i))
    (hlarge : ∀ i, 9 ≤ (t i).norm) (hbound : ∀ i, (t i).norm ≤ 10^1100)
    (hneA : ∀ i, t i ≠ smallPairA_35) (hneB : ∀ i, t i ≠ smallPairB_35) : False := by
  have hpos : 0 < discriminant 1 2 := by decide
  have hroot : ∃ r0, r0*r0 = smallPairA_35*smallPairB_35+1 :=
    (hasSquareRoot_iff hpos _).1 (by decide +kernel)
  apply small_pair_graph_excludes_three_full_ring hK phi hpos e smallPairA_35 smallPairB_35
    (by decide) (by decide) (by decide) hroot (by decide) (by decide)
    (10^1100) seedRootDisk_1_2 smallPairClosure_35 smallPairLarge_35
    smallPairSieve_1_2 smallPairSieve_1_2_valid ?_
    smallPairSeeds_35_checked smallPairClosure_35_checked smallPairFilter_35_checked
    smallPairNoTriangle_35_checked t ht hpair hlarge hbound hneA hneB
  intro q hq
  rw [seedRootDisk_1_2_eq, List.mem_toFinset] at hq
  exact hq

end D1Bound5
end

