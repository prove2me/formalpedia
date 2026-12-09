-- Prove2me | solution 1 for Noba2021.Bridges.decreasingCashLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:46:27.877907+00:00
-- url     : https://prove2.me/submissions/56e00085-e49c-40d9-8573-38a41e194482

import Mathlib
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (A : ℕ → ℝ≥0 → ℝ)
    (hn : ∀ n t, 0 ≤ A n t)
    (hm : ∀ n, Monotone (A n))
    (hr : ∀ n t, ContinuousWithinAt (A n) (Ici t) t)
    (ha : ∀ t, Antitone (fun n => A n t))
    (hg : ∀ n m, n ≤ m → Monotone (fun t => A n t-A m t)) :
    let B (t : ℝ≥0) := ⨅ n, A n t
    (∀ t, 0 ≤ B t) ∧ Monotone B ∧
      (∀ t, ContinuousWithinAt B (Ici t) t) ∧
      (∀ t, Tendsto (fun n => A n t) atTop (𝓝 (B t))) ∧
      (∀ n, Monotone (fun t => A n t-B t) ∧ 0 ≤ A n 0-B 0 ∧
        ∀ t, ContinuousWithinAt (fun u => A n u-B u) (Ici t) t) := by
  dsimp only
  let B (t : ℝ≥0) := ⨅ n, A n t
  have hb (t : ℝ≥0) : BddBelow (range (fun n => A n t)) := ⟨0,fun _ ⟨n,he⟩ => he ▸ hn n t⟩
  have hB (t : ℝ≥0) : 0 ≤ B t := le_ciInf (fun n => hn n t)
  have hc (t : ℝ≥0) (n : ℕ) : B t ≤ A n t := ciInf_le (hb t) n
  have hL (t : ℝ≥0) : Tendsto (fun n => A n t) atTop (𝓝 (B t)) :=
    tendsto_atTop_ciInf (ha t) (hb t)
  have hMo : Monotone B := fun s t hst =>
    le_ciInf (fun n => (hc s n).trans (hm n hst))
  have hR (t : ℝ≥0) : ContinuousWithinAt B (Ici t) t := by
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro l hl
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hl.trans_le (hMo hs)
    · intro u hu
      obtain ⟨n,hn⟩ := ((hL t).eventually (gt_mem_nhds hu)).exists
      filter_upwards [(hr n t).eventually (gt_mem_nhds hn)] with s hs
      exact (hc s n).trans_lt hs
  refine ⟨hB,hMo,hR,hL,fun n => ⟨?_,sub_nonneg.mpr (hc 0 n),fun t => (hr n t).sub (hR t)⟩⟩
  intro s t hst
  have hs : Tendsto (fun m => A n s-A m s) atTop (𝓝 (A n s-B s)) :=
    tendsto_const_nhds.sub (hL s)
  have ht : Tendsto (fun m => A n t-A m t) atTop (𝓝 (A n t-B t)) :=
    tendsto_const_nhds.sub (hL t)
  exact le_of_tendsto_of_tendsto hs ht ((eventually_ge_atTop n).mono fun m hmn => hg n m hmn hst)
