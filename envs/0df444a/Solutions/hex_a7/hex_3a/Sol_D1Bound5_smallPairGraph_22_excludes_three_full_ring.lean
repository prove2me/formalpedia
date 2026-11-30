-- Prove2me | solution 1 for D1Bound5.smallPairGraph_22_excludes_three_full_ring
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T01:33:51.334564+00:00
-- url     : https://prove2.me/submissions/d65052ab-7bf2-4d0a-964f-c286d0ce8a8b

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
import Definitions.hex_c2.hex_09.Def_D1Bound5_SmallPairGraphInputs22_Definitions_001
import Definitions.hex_ab.hex_8d.Def_D1Bound5_SmallPairGraphInputs22_Definitions_002
import Definitions.hex_12.hex_fa.Def_D1Bound5_SmallPairGraphInputs22_Definitions_003
import Definitions.hex_c9.hex_c3.Def_D1Bound5_SmallPairSieve_1_1_Definitions
import Definitions.hex_23.hex_fb.Def_D1Bound5_SquareTest_Definitions
import Theorems.hex_9c.hex_06.Thm_D1Bound5_QuadInt_hasSquareRoot_iff
import Theorems.hex_82.hex_a7.Thm_D1Bound5_seedRootDisk_1_1_eq
import Theorems.hex_86.hex_ca.Thm_D1Bound5_smallPairClosure_22_checked
import Theorems.hex_52.hex_77.Thm_D1Bound5_smallPairFilter_22_checked
import Theorems.hex_b7.hex_ad.Thm_D1Bound5_smallPairNoTriangle_22_checked
import Theorems.hex_4a.hex_a3.Thm_D1Bound5_smallPairSeeds_22_checked
import Theorems.hex_2e.hex_0d.Thm_D1Bound5_smallPairSieve_1_1_valid
import Theorems.hex_3d.hex_5c.Thm_D1Bound5_small_pair_graph_excludes_three_full_ring

section
open scoped NumberField
open Module

namespace D1Bound5
open QuadInt

/-- Complete large-extension triangle exclusion for pair-table row 22. -/
theorem _root_.solution
    {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (hK : finrank ℚ K = 2) (phi : K →+* ℂ)
    (e : QuadInt 1 1 ≃+* 𝓞 K) (t : Fin 3 → QuadInt 1 1)
    (ht : IsD1Tuple t)
    (hpair : ∀ i, PairExtension smallPairA_22 smallPairB_22 (t i))
    (hlarge : ∀ i, 9 ≤ (t i).norm) (hbound : ∀ i, (t i).norm ≤ 10^1100)
    (hneA : ∀ i, t i ≠ smallPairA_22) (hneB : ∀ i, t i ≠ smallPairB_22) : False := by
  have hpos : 0 < discriminant 1 1 := by decide
  have hroot : ∃ r0, r0*r0 = smallPairA_22*smallPairB_22+1 :=
    (hasSquareRoot_iff hpos _).1 (by decide +kernel)
  apply small_pair_graph_excludes_three_full_ring hK phi hpos e smallPairA_22 smallPairB_22
    (by decide) (by decide) (by decide) hroot (by decide) (by decide)
    (10^1100) seedRootDisk_1_1 smallPairClosure_22 smallPairLarge_22
    smallPairSieve_1_1 smallPairSieve_1_1_valid ?_
    smallPairSeeds_22_checked smallPairClosure_22_checked smallPairFilter_22_checked
    smallPairNoTriangle_22_checked t ht hpair hlarge hbound hneA hneB
  intro q hq
  rw [seedRootDisk_1_1_eq, List.mem_toFinset] at hq
  exact hq

end D1Bound5
end
