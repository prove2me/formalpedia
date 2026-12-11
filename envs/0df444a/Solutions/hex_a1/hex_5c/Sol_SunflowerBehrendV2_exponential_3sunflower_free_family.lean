-- Prove2me | solution 1 for SunflowerBehrendV2.exponential_3sunflower_free_family
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:57:45.892698+00:00
-- url     : https://prove2.me/submissions/dee2a67c-8517-4031-b4eb-5f43eeca451c

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE
import Theorems.hex_84.hex_e9.Thm_SunflowerBehrendV2_abbott_hanson_exponential_power
import Theorems.hex_9d.hex_b6.Thm_SunflowerBehrendV2_triangle_base_3sunflower_free

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution (t : Nat) :
    ∃ (Ut : Nat) (Ft : List (List Nat)),
      Ft.length = 3 ^ t ∧
      AllUniform (2 * t) Ft ∧
      PairwiseDistinctSets Ft ∧
      SunflowerFree 3 Ft ∧
      (∀ A ∈ Ft, ∀ x ∈ A, x < Ut) := by
  have htri := triangle_base_3sunflower_free
  have hpow := abbott_hanson_exponential_power (by decide : 2 ≤ 3) htri.2.2.2.2 htri.2.1 htri.2.2.1 htri.2.2.2.1 t
  rcases hpow with ⟨Ut, Ft, hlen, hunif, hdist, hfree, hbound⟩
  refine ⟨Ut, Ft, ?_, ?_, hdist, hfree, hbound⟩
  · rw [htri.1] at hlen; exact hlen
  · rw [Nat.mul_comm] at hunif; exact hunif
