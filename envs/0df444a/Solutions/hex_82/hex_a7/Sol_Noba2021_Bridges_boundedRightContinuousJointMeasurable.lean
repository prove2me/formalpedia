-- Prove2me | solution 1 for Noba2021.Bridges.boundedRightContinuousJointMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:14:06.532837+00:00
-- url     : https://prove2.me/submissions/172d89b7-cd97-4643-acb3-38bc958ec58e

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hM : ∀ t ≤ T, Measurable (X t))
    (hC : ∀ ω t, ContinuousWithinAt (fun s => X s ω) (Ici t) t) :
    Measurable (fun p : (Iic T) × Ω => X p.1 p.2) := by
  let k (n : ℕ) (u : Iic T) : ℕ := ⌈((n:ℝ)+1)*(u.val:ℝ)⌉₊
  let v (n m : ℕ) : ℝ≥0 := min T ((m:ℝ≥0)/((n:ℝ≥0)+1))
  let G (n : ℕ) (p : (Iic T) × Ω) := X (v n (k n p.1)) p.2
  have hm (n : ℕ) : Measurable (G n) := by
    have h : Measurable (fun p : ℕ × Ω => X (v n p.1) p.2) :=
      measurable_from_prod_countable_right (fun m => by
        change Measurable (X (v n m))
        exact hM _ (min_le_left _ _))
    have hc : Measurable (fun u : Iic T => (u.val:ℝ)) :=
      NNReal.continuous_coe.measurable.comp measurable_subtype_coe
    have hk : Measurable (k n) := Nat.measurable_ceil.comp
      (measurable_const.mul hc)
    have hP : Measurable (fun p : (Iic T) × Ω => (k n p.1,p.2)) :=
      (hk.comp measurable_fst).prodMk measurable_snd
    unfold G
    change Measurable ((fun p : ℕ × Ω => X (v n p.1) p.2) ∘
      (fun p : (Iic T) × Ω => (k n p.1,p.2)))
    exact h.comp hP
  apply measurable_of_tendsto_metrizable' atTop hm
  rw [tendsto_pi_nhds]
  intro p
  have hL (n : ℕ) : p.1.val ≤ v n (k n p.1) := by
    have hn : 0 < (n:ℝ)+1 := by positivity
    have hq : (p.1.val:ℝ) ≤ (k n p.1:ℝ)/((n:ℝ)+1) := by
      apply (le_div_iff₀ hn).mpr
      simpa only [k,mul_comm] using Nat.le_ceil (((n:ℝ)+1)*(p.1.val:ℝ))
    apply le_min p.1.2
    exact_mod_cast hq
  have hU (n : ℕ) : (v n (k n p.1):ℝ) ≤ (p.1.val:ℝ)+1/((n:ℝ)+1) := by
    have hn : 0 < (n:ℝ)+1 := by positivity
    have hk := (Nat.ceil_lt_add_one (a := ((n:ℝ)+1)*(p.1.val:ℝ)) (by positivity)).le
    have H : (k n p.1:ℝ)/((n:ℝ)+1) ≤ (p.1.val:ℝ)+1/((n:ℝ)+1) := by
      apply (div_le_iff₀ hn).mpr
      have hh : ((p.1.val:ℝ)+1/((n:ℝ)+1))*((n:ℝ)+1) =
          ((n:ℝ)+1)*(p.1.val:ℝ)+1 := by field_simp [hn.ne'] <;> ring
      rw [hh]
      exact hk
    have H' : (v n (k n p.1):ℝ) ≤ (k n p.1:ℝ)/((n:ℝ)+1) := by
      unfold v
      exact_mod_cast (min_le_right T ((k n p.1:ℝ≥0)/((n:ℝ≥0)+1)))
    exact H'.trans H
  have hr : Tendsto (fun n => (v n (k n p.1):ℝ)) atTop (𝓝 (p.1.val:ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => by exact_mod_cast hL n) hU
    simpa only [add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (p.1.val:ℝ)
  have ht : Tendsto (fun n => v n (k n p.1)) atTop (𝓝[Ici p.1.val] p.1.val) :=
    tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp hr,Eventually.of_forall hL⟩
  exact (hC p.2 p.1.val).tendsto.comp ht
