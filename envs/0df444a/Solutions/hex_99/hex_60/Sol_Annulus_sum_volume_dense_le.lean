-- Prove2me | solution 1 for Annulus.sum_volume_dense_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:24:32.575559+00:00
-- url     : https://prove2.me/submissions/81a25823-4dc9-4452-9b9e-641e9c76c912

module
public import Definitions.hex_51.hex_80.Def_PlanksLean_Overlap_Dense
public import Definitions.hex_de.hex_ca.Def_PlanksLean_Overlap_Vitali
public import Definitions.hex_53.hex_d8.Def_PlanksLean_Overlap_Pruning
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Theorems.hex_c7.hex_44.Thm_Annulus_Plank_measurableSet_carrier
public import Theorems.hex_9c.hex_42.Thm_Annulus_denseRegion_subset_unitDisk
public import Theorems.hex_3f.hex_36.Thm_Annulus_isOpen_denseRegion


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
open Classical
namespace Annulus
theorem _root_.solution (P : ι → Plank) {pairs : Finset (ι × ι)} (hp : IsPruning P pairs)
    (δ : ℝ) :
    ∑ p ∈ pairs, volume (denseRegion P δ ∩ ((P p.1).carrier ∪ (P p.2).carrier) ∩
        closedBall 0 (5 * kRho)) ≤ volume (denseRegion P δ) + excessF P := by
  set U := denseRegion P δ
  set S : ι × ι → Set Plane := fun p =>
    U ∩ ((P p.1).carrier ∪ (P p.2).carrier) ∩ closedBall 0 (5 * kRho) with hS
  have hSm : ∀ p, MeasurableSet (S p) := fun p =>
    (((isOpen_denseRegion P δ).measurableSet.inter
      ((P p.1).measurableSet_carrier.union (P p.2).measurableSet_carrier)).inter
      measurableSet_closedBall)
  have hUm : MeasurableSet U := (isOpen_denseRegion P δ).measurableSet
  -- pointwise bound
  have hpt : ∀ x, ∑ p ∈ pairs, (S p).indicator (1 : Plane → ℝ≥0∞) x ≤
      U.indicator (fun x => (countF P x : ℝ≥0∞)) x := by
    intro x
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      have h1 : ∀ p ∈ pairs, (S p).indicator (1 : Plane → ℝ≥0∞) x ≤
          (({p.1, p.2} : Finset ι).filter fun k => x ∈ (P k).carrier).card := by
        intro p _
        by_cases hxp : x ∈ S p
        · rw [Set.indicator_of_mem hxp, Pi.one_apply]
          have hx' : x ∈ (P p.1).carrier ∪ (P p.2).carrier := hxp.1.2
          have : 0 < (({p.1, p.2} : Finset ι).filter fun k => x ∈ (P k).carrier).card := by
            rw [Finset.card_pos]
            rcases hx' with h | h
            · exact ⟨p.1, by simp [h]⟩
            · exact ⟨p.2, by simp [h]⟩
          exact_mod_cast this
        · rw [Set.indicator_of_notMem hxp]; exact zero_le
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Nat.cast_sum, ← Finset.card_biUnion]
      · unfold countF
        exact_mod_cast Finset.card_le_card (fun k hk => by
          simp only [Finset.mem_biUnion, Finset.mem_filter] at hk
          obtain ⟨_, _, _, hk⟩ := hk
          simp [hk])
      · intro p hp' q hq' hpq
        have hd := hp.disjoint (Finset.mem_coe.2 hp') (Finset.mem_coe.2 hq') hpq
        simp only [Function.onFun] at hd ⊢
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hk1 hk2
        exact Set.disjoint_left.1 hd (show k ∈ ({p.1, p.2} : Set ι) by
          rcases hk1.1 with h | h <;> simp [h]) (show k ∈ ({q.1, q.2} : Set ι) by
          rcases hk2.1 with h | h <;> simp [h])
    · rw [Set.indicator_of_notMem hx]
      refine le_of_eq (Finset.sum_eq_zero fun p _ => ?_)
      exact Set.indicator_of_notMem (fun h => hx h.1.1) _
  calc ∑ p ∈ pairs, volume (S p)
      = ∑ p ∈ pairs, ∫⁻ x, (S p).indicator 1 x := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [lintegral_indicator_one (hSm p)]
    _ = ∫⁻ x, ∑ p ∈ pairs, (S p).indicator 1 x := by
        rw [lintegral_finset_sum]
        intro p _
        exact measurable_one.indicator (hSm p)
    _ ≤ ∫⁻ x, U.indicator (fun x => (countF P x : ℝ≥0∞)) x := lintegral_mono hpt
    _ = ∫⁻ x in U, (countF P x : ℝ≥0∞) := lintegral_indicator hUm _
    _ ≤ ∫⁻ x in U, (1 + ((countF P x : ℝ≥0∞) - 1)) := by
        refine lintegral_mono fun x => ?_
        rw [add_comm]; exact le_tsub_add
    _ = volume U + ∫⁻ x in U, ((countF P x : ℝ≥0∞) - 1) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
    _ ≤ volume U + excessF P := by
        gcongr
        exact lintegral_mono_set (denseRegion_subset_unitDisk P δ)
end Annulus
