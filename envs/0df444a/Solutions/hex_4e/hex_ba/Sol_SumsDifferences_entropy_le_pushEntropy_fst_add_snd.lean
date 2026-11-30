-- Prove2me | solution 1 for SumsDifferences.entropy_le_pushEntropy_fst_add_snd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:59:41.859368+00:00
-- url     : https://prove2.me/submissions/98893e08-7c24-41d3-b7a7-0a61b47eb049

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Theorems.hex_92.hex_b2.Thm_SumsDifferences_entropy_le_of_gibbs
public import Theorems.hex_61.hex_0b.Thm_SumsDifferences_pushWeight_nonneg
public import Theorems.hex_ae.hex_49.Thm_SumsDifferences_sum_pushWeight


set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
namespace SumsDifferences
theorem _root_.solution {K : Finset (α × β)} {P : α × β → ℝ}
    (hP : ∀ z ∈ K, 0 ≤ P z) (hsum : ∑ z ∈ K, P z = 1) :
    entropy K P ≤ pushEntropy K P Prod.fst + pushEntropy K P Prod.snd := by
  classical
  set pf := pushWeight K P Prod.fst with hpf
  set pg := pushWeight K P Prod.snd with hpg
  have hpf0 : ∀ a, 0 ≤ pf a := fun a => pushWeight_nonneg hP a
  have hpg0 : ∀ b, 0 ≤ pg b := fun b => pushWeight_nonneg hP b
  -- each marginal dominates the joint weight
  have hdom1 : ∀ z ∈ K, P z ≤ pf z.1 := by
    intro z hz
    refine Finset.single_le_sum (f := P) (fun i hi => hP i (Finset.mem_filter.mp hi).1) ?_
    exact Finset.mem_filter.mpr ⟨hz, rfl⟩
  have hdom2 : ∀ z ∈ K, P z ≤ pg z.2 := by
    intro z hz
    refine Finset.single_le_sum (f := P) (fun i hi => hP i (Finset.mem_filter.mp hi).1) ?_
    exact Finset.mem_filter.mpr ⟨hz, rfl⟩
  -- Gibbs against the product of the marginals
  have hKsub : K ⊆ (K.image Prod.fst) ×ˢ (K.image Prod.snd) := by
    intro z hz
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, Finset.mem_image_of_mem _ hz⟩
  have hqsum : ∑ z ∈ K, pf z.1 * pg z.2 ≤ ∑ z ∈ K, P z := by
    rw [hsum]
    calc ∑ z ∈ K, pf z.1 * pg z.2
        ≤ ∑ z ∈ (K.image Prod.fst) ×ˢ (K.image Prod.snd), pf z.1 * pg z.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hKsub
            (fun z _ _ => mul_nonneg (hpf0 _) (hpg0 _))
      _ = (∑ a ∈ K.image Prod.fst, pf a) * (∑ b ∈ K.image Prod.snd, pg b) := by
          rw [Finset.sum_product, ← Finset.sum_mul_sum]
      _ = 1 := by
          rw [hpf, hpg, sum_pushWeight, sum_pushWeight, hsum, mul_one]
  have hgibbs := entropy_le_of_gibbs (s := K) (p := P) (q := fun z => pf z.1 * pg z.2)
    hP (fun z _ => mul_nonneg (hpf0 _) (hpg0 _))
    (fun z hz hpos => mul_pos (lt_of_lt_of_le hpos (hdom1 z hz))
      (lt_of_lt_of_le hpos (hdom2 z hz))) hqsum
  -- split the cross entropy into the two marginal cross entropies
  have hsplit : ∀ z ∈ K, -(P z * Real.log (pf z.1 * pg z.2))
      = -(P z * Real.log (pf z.1)) + -(P z * Real.log (pg z.2)) := by
    intro z hz
    rcases eq_or_lt_of_le (hP z hz) with h | h
    · simp [← h]
    · rw [Real.log_mul (ne_of_gt (lt_of_lt_of_le h (hdom1 z hz)))
        (ne_of_gt (lt_of_lt_of_le h (hdom2 z hz)))]
      ring
  have hm1 : ∑ z ∈ K, -(P z * Real.log (pf z.1)) = pushEntropy K P Prod.fst := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun z : α × β => z.1) (t := K.image Prod.fst)
      (fun z hz => Finset.mem_image_of_mem _ hz)
      (fun z => -(P z * Real.log (pf z.1)))]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hc : ∀ z ∈ K.filter (fun z : α × β => z.1 = a),
        -(P z * Real.log (pf z.1)) = -(P z * Real.log (pf a)) := by
      intro z hz; rw [(Finset.mem_filter.mp hz).2]
    rw [Finset.sum_congr rfl hc]
    have hfac : ∑ z ∈ K.filter (fun z : α × β => z.1 = a), -(P z * Real.log (pf a))
        = -((∑ z ∈ K.filter (fun z : α × β => z.1 = a), P z) * Real.log (pf a)) := by
      rw [Finset.sum_mul]; simp
    rw [hfac]
    simp [Real.negMulLog, hpf, pushWeight]
  have hm2 : ∑ z ∈ K, -(P z * Real.log (pg z.2)) = pushEntropy K P Prod.snd := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun z : α × β => z.2) (t := K.image Prod.snd)
      (fun z hz => Finset.mem_image_of_mem _ hz)
      (fun z => -(P z * Real.log (pg z.2)))]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hc : ∀ z ∈ K.filter (fun z : α × β => z.2 = b),
        -(P z * Real.log (pg z.2)) = -(P z * Real.log (pg b)) := by
      intro z hz; rw [(Finset.mem_filter.mp hz).2]
    rw [Finset.sum_congr rfl hc]
    have hfac : ∑ z ∈ K.filter (fun z : α × β => z.2 = b), -(P z * Real.log (pg b))
        = -((∑ z ∈ K.filter (fun z : α × β => z.2 = b), P z) * Real.log (pg b)) := by
      rw [Finset.sum_mul]; simp
    rw [hfac]
    simp [Real.negMulLog, hpg, pushWeight]
  refine hgibbs.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hm1, hm2]
end SumsDifferences
