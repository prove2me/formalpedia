-- Prove2me | solution 1 for GreedyUniformity.uniformFibres_implies_vertexOrders_le_three_mul_ordersSelecting
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:01:42.667802+00:00
-- url     : https://prove2.me/submissions/67b4df75-8219-4907-a716-238962d7a206

module
public import Definitions.hex_20.hex_f9.Def_GreedyUniformity_Pendant
public import Definitions.hex_08.hex_0c.Def_GreedyUniformity_Marginal
public import Theorems.hex_77.hex_54.Thm_GreedyUniformity_maximalIndependentSetsContaining_nonempty
public import Theorems.hex_f0.hex_f9.Thm_GreedyUniformity_ordersSelecting_card_eq_sum_fibreCount
public import Theorems.hex_1e.hex_c8.Thm_GreedyUniformity_maximalIndependentSets_partition_card
public import Theorems.hex_2e.hex_2f.Thm_GreedyUniformity_mem_maximalIndependentSetsContaining_iff
public import Theorems.hex_da.hex_ad.Thm_GreedyUniformity_mem_maximalIndependentSetsExcluding_iff
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
public import Theorems.hex_17.hex_04.Thm_GreedyUniformity_sum_fibreCount_eq_vertexOrders_card
attribute [local simp] GreedyUniformity.mem_maximalIndependentSetsContaining_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSetsExcluding_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff



set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution
    (G : SimpleGraph V) (y : V)
    (hcount :
      (maximalIndependentSetsExcluding G y).card ≤
        2 * (maximalIndependentSetsContaining G y).card)
    (hU : UniformFibres G) :
    (vertexOrders (V := V)).card ≤ 3 * (ordersSelecting G y).card := by
  classical
  obtain ⟨I0, hI0⟩ := maximalIndependentSetsContaining_nonempty G y
  let c : ℕ := fibreCount G I0
  have hI0max : IsMaximalIndependent G I0 :=
    (mem_maximalIndependentSetsContaining_iff G).1 hI0 |>.1
  have hsel :
      (ordersSelecting G y).card =
        (maximalIndependentSetsContaining G y).card * c := by
    rw [ordersSelecting_card_eq_sum_fibreCount]
    calc
      (∑ I ∈ maximalIndependentSetsContaining G y, fibreCount G I) =
          ∑ _I ∈ maximalIndependentSetsContaining G y, c := by
            apply Finset.sum_congr rfl
            intro I hI
            exact hU ((mem_maximalIndependentSetsContaining_iff G).1 hI |>.1) hI0max
      _ = (maximalIndependentSetsContaining G y).card * c := by
            simp
  have htot :
      (vertexOrders (V := V)).card =
        (maximalIndependentSets G).card * c := by
    rw [← sum_fibreCount_eq_vertexOrders_card G]
    calc
      (∑ I ∈ maximalIndependentSets G, fibreCount G I) =
          ∑ _I ∈ maximalIndependentSets G, c := by
            apply Finset.sum_congr rfl
            intro I hI
            exact hU ((mem_maximalIndependentSets_iff G).1 hI) hI0max
      _ = (maximalIndependentSets G).card * c := by
            simp
  have hpart := maximalIndependentSets_partition_card G y
  calc
    (vertexOrders (V := V)).card =
        (maximalIndependentSets G).card * c := htot
    _ = ((maximalIndependentSetsContaining G y).card +
          (maximalIndependentSetsExcluding G y).card) * c := by
          rw [hpart]
    _ ≤ ((maximalIndependentSetsContaining G y).card +
          2 * (maximalIndependentSetsContaining G y).card) * c := by
          exact Nat.mul_le_mul_right c
            (Nat.add_le_add_left hcount
              (maximalIndependentSetsContaining G y).card)
    _ = 3 * ((maximalIndependentSetsContaining G y).card * c) := by
          ring
    _ = 3 * (ordersSelecting G y).card := by
          rw [← hsel]
end GreedyUniformity
