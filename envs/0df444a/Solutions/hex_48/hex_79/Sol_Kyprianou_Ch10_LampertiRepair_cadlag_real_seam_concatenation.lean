-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.cadlag_real_seam_concatenation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:51:02.722222+00:00
-- url     : https://prove2.me/submissions/35b2d01e-0726-40bc-9409-1699827639f3

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

open Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (f g lf lg : ℝ≥0 → ℝ) (a : ℝ≥0) (b : ℝ)
    (hF : ∀ t < a, ContinuousWithinAt f (Ici t) t)
    (hFL : ∀ t, 0 < t → t < a → Tendsto f (𝓝[<] t) (𝓝 (lf t)))
    (hFJ : ∀ t, 0 < t → t < a → lf t ≤ f t)
    (hB : Tendsto f (𝓝[<] a) (𝓝 b))
    (hG : ∀ t, ContinuousWithinAt g (Ici t) t)
    (hGL : ∀ t, 0 < t → Tendsto g (𝓝[<] t) (𝓝 (lg t)))
    (hGJ : ∀ t, 0 < t → lg t ≤ g t) (h0 : g 0 = 0) :
    let V (t : ℝ≥0) := if t < a then f t else b + g (t-a)
    let L (t : ℝ≥0) := if t < a then lf t else if t = a then b else b + lg (t-a)
    (∀ t, ContinuousWithinAt V (Ici t) t) ∧
    ∀ t, 0 < t → Tendsto V (𝓝[<] t) (𝓝 (L t)) ∧ L t ≤ V t := by
  let V (t : ℝ≥0) := if t < a then f t else b + g (t-a)
  let L (t : ℝ≥0) := if t < a then lf t else if t = a then b else b + lg (t-a)
  have hc : Continuous (fun t : ℝ≥0 => t-a) := continuous_id.sub continuous_const
  have hcR (t : ℝ≥0) : Tendsto (fun u : ℝ≥0 => u-a) (𝓝[≥] t) (𝓝[≥] (t-a)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hc.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin (s := Ici t)] with u hu
    exact tsub_le_tsub_right hu a
  refine ⟨?_,?_⟩
  · intro t
    change Tendsto V (𝓝[≥] t) (𝓝 (V t))
    by_cases h : t < a
    · have hNear : ∀ᶠ u in 𝓝[≥] t, u < a := nhdsWithin_le_nhds (gt_mem_nhds h)
      have hEq : f =ᶠ[𝓝[≥] t] V := hNear.mono fun u hu => (if_pos hu).symm
      simpa only [V,if_pos h] using (hF t h).tendsto.congr' hEq
    · have hNear : ∀ᶠ u in 𝓝[≥] t, ¬ u < a :=
        Filter.Eventually.mono (self_mem_nhdsWithin : ∀ᶠ u in 𝓝[≥] t, u ∈ Ici t) fun u hu => not_lt_of_ge ((le_of_not_gt h).trans hu)
      have hEq : (fun u => b + g (u-a)) =ᶠ[𝓝[≥] t] V := hNear.mono fun u hu => (if_neg hu).symm
      have H : Tendsto (fun u => b + g (u-a)) (𝓝[≥] t) (𝓝 (b + g (t-a))) :=
        tendsto_const_nhds.add ((hG (t-a)).tendsto.comp (hcR t))
      rw [show V t = b + g (t-a) from if_neg h]
      exact H.congr' hEq
  · intro t ht
    change Tendsto V (𝓝[<] t) (𝓝 (L t)) ∧ L t ≤ V t
    rcases lt_trichotomy t a with h | rfl | h
    · have hNear : ∀ᶠ u in 𝓝[<] t, u < a :=
        Filter.Eventually.mono (self_mem_nhdsWithin : ∀ᶠ u in 𝓝[<] t, u ∈ Iio t) fun u hu => (show u < t from hu).trans h
      have hEq : f =ᶠ[𝓝[<] t] V := hNear.mono fun u hu => (if_pos hu).symm
      exact ⟨by simpa only [L,if_pos h] using (hFL t ht h).congr' hEq,
        by simpa only [L,V,if_pos h] using hFJ t ht h⟩
    · have hEq : f =ᶠ[𝓝[<] t] V :=
        Filter.Eventually.mono (self_mem_nhdsWithin : ∀ᶠ u in 𝓝[<] t, u ∈ Iio t) fun u hu => (if_pos (show u < t from hu)).symm
      simp only [V,L,lt_irrefl,if_false,if_true,tsub_self,h0,add_zero,le_refl,and_true]
      exact hB.congr' hEq
    · have hNear : ∀ᶠ u in 𝓝[<] t, a < u := nhdsWithin_le_nhds (lt_mem_nhds h)
      have hC : Tendsto (fun u : ℝ≥0 => u-a) (𝓝[<] t) (𝓝[<] (t-a)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨hc.continuousWithinAt,?_⟩
        filter_upwards [self_mem_nhdsWithin (s := Iio t),hNear] with u hu hu'
        change u-a < t-a
        exact tsub_lt_tsub_right_of_le hu'.le (show u < t from hu)
      have hEq : (fun u => b + g (u-a)) =ᶠ[𝓝[<] t] V :=
        hNear.mono fun u hu => (if_neg (not_lt_of_ge hu.le)).symm
      have H : Tendsto (fun u => b + g (u-a)) (𝓝[<] t) (𝓝 (b + lg (t-a))) :=
        tendsto_const_nhds.add ((hGL _ (tsub_pos_of_lt h)).comp hC)
      rw [show L t = b+lg (t-a) from by simp [L,not_lt_of_ge h.le,ne_of_gt h],
          show V t = b+g (t-a) from if_neg (not_lt_of_ge h.le)]
      exact ⟨H.congr' hEq,by linarith [hGJ _ (tsub_pos_of_lt h)]⟩

