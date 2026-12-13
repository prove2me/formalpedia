-- Prove2me | solution 1 for RefractedLevy2010.Bridges.boundedFeedbackPicardLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:27:23.821522+00:00
-- url     : https://prove2.me/submissions/adea67eb-5647-4a87-83a7-361a225de135

import Mathlib
import Theorems.hex_5f.hex_11.Thm_RefractedLevy2010_Bridges_boundedFeedbackPicardEstimate

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

theorem solution (F : ℝ → ℝ) (hF : Measurable F)
    (r : ℝ → ℝ) (hr : Continuous r) (δ L : ℝ)
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hr1 : ∀ x, |r x| ≤ 1)
    (hrL : ∀ x y, |r x - r y| ≤ L * |x-y|)
    (C : ℕ → ℝ → ℝ)
    (hC0 : ∀ s, C 0 s = 0)
    (hC : ∀ n s, C (n+1) s = δ * ∫ t in (0 : ℝ)..s, r (F t - C n t)) :
    ∃ c : ℝ → ℝ, Measurable c ∧ (∀ s ≥ 0, Tendsto (fun n => C n s) atTop (𝓝 (c s))) ∧
      ∀ s ≥ 0, c s = δ * ∫ t in (0 : ℝ)..s, r (F t - c t) := by
  classical
  obtain ⟨hm, hb⟩ := RefractedLevy2010.Bridges.boundedFeedbackPicardEstimate
    F hF r hr.measurable δ L hδ hL hr1 hrL C hC0 hC
  have hlim (s : ℝ) (hs : 0 ≤ s) : ∃ l : ℝ, Tendsto (fun n => C n s) atTop (𝓝 l) := by
    apply cauchySeq_tendsto_of_complete
    let B : ℕ → ℝ := fun n => δ * s * ((δ*L*s)^n / n.factorial)
    have hB : Summable B := (Real.summable_pow_div_factorial (δ*L*s)).mul_left (δ*s)
    refine cauchySeq_of_dist_le_of_summable B (fun n => ?_) hB
    rw [Real.dist_eq, abs_sub_comm]
    refine (hb n s hs).trans ?_
    dsimp [B]
    rw [show (δ*L*s)^n = (δ*L)^n*s^n from mul_pow (δ*L) s n, pow_succ s]
    have hm' : (0 : ℝ) ≤ δ * (δ*L)^n := by positivity
    have hd : ((n.factorial : ℕ) : ℝ) ≤ (((n+1).factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    calc
      δ * (δ*L)^n / ((n+1).factorial : ℝ) * (s^n*s)
          ≤ δ * (δ*L)^n / (n.factorial : ℝ) * (s^n*s) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hm' (by positivity) hd)
          (mul_nonneg (pow_nonneg hs _) hs)
      _ = δ*s*((δ*L)^n*s^n/(n.factorial : ℝ)) := by ring
  let c : ℝ → ℝ := fun s => if hs : 0 ≤ s then (hlim s hs).choose else 0
  have hc (s : ℝ) (hs : 0 ≤ s) : Tendsto (fun n => C n s) atTop (𝓝 (c s)) := by
    simpa only [c, dif_pos hs] using (hlim s hs).choose_spec
  have hcm : Measurable c := by
    let D : ℕ → ℝ → ℝ := fun n s => if 0 ≤ s then C n s else 0
    refine measurable_of_tendsto_metrizable (f := D)
      (fun n => (hm n).ite (measurableSet_le measurable_const measurable_id) measurable_const)
      (tendsto_pi_nhds.mpr fun s => ?_)
    change Tendsto (fun n => D n s) atTop (𝓝 (c s))
    by_cases hs : 0 ≤ s
    · simpa only [D, if_pos hs] using hc s hs
    · simpa [D, c, hs] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  refine ⟨c, hcm, hc, fun s hs => ?_⟩
  have hi : Tendsto (fun n => ∫ t in (0 : ℝ)..s, r (F t - C n t)) atTop
      (𝓝 (∫ t in (0 : ℝ)..s, r (F t - c t))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ => (1 : ℝ))
    · exact Eventually.of_forall fun n =>
        (hr.measurable.comp (hF.sub (hm n))).aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun t _ => by
        simpa only [Real.norm_eq_abs] using hr1 (F t - C n t)
    · exact intervalIntegrable_const
    · rw [uIoc_of_le hs]
      exact Eventually.of_forall fun t ht =>
        (hr.continuousAt.tendsto.comp (tendsto_const_nhds.sub (hc t ht.1.le)))
  have hright := (tendsto_const_nhds : Tendsto (fun _ : ℕ => δ) atTop (𝓝 δ)).mul hi
  have hleft := (hc s hs).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hleft (hright.congr fun n => (hC n s).symm)
