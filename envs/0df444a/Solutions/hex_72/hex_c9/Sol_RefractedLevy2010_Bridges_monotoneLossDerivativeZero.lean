-- Prove2me | solution 1 for RefractedLevy2010.Bridges.monotoneLossDerivativeZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:08:34.022381+00:00
-- url     : https://prove2.me/submissions/a162c93d-8a7d-4dac-8430-b647211afae8

import Mathlib

open MeasureTheory Set Filter
open scoped Topology ENNReal

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : ℝ → Ω → ℝ) (hS : Measurable (Function.uncurry S))
    (hM : ∀ᵐ ω ∂P, Monotone (fun t => S t ω))
    (hL : ∀ t : ℝ, 0 < t →
      Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal
        (1 - Real.exp (-((n : ℝ)+1) * (S (t+1/((n : ℝ)+1)) ω-S t ω))) ∂P)
        atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ᵐ t : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), HasDerivAt (fun t => S t ω) 0 t := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ)+1)
  let Q (n : ℕ) (z : ℝ × Ω) : ℝ := ((n : ℝ)+1) * (S (z.1+e n) z.2-S z.1 z.2)
  let f (n : ℕ) (z : ℝ × Ω) : ℝ≥0∞ := ENNReal.ofReal (1-Real.exp (-(Q n z)))
  have hm (n : ℕ) : Measurable (f n) := by
    have h0 : Measurable (fun z : ℝ × Ω => S z.1 z.2) := hS
    have h1 : Measurable (fun z : ℝ × Ω => S (z.1+e n) z.2) :=
      hS.comp ((measurable_fst.add measurable_const).prodMk measurable_snd)
    exact (measurable_const.sub ((measurable_const.mul (h1.sub h0)).neg.exp)).ennreal_ofReal
  have hzero : ∀ᵐ t ∂μ, ∀ᵐ ω ∂P, liminf (fun n => f n (t,ω)) atTop = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with t ht
    have hFm (n : ℕ) : Measurable (fun ω => f n (t,ω)) :=
      (hm n).comp (measurable_const.prodMk measurable_id)
    have hx := lintegral_liminf_le (μ := P) (u := atTop) (f := fun n ω => f n (t,ω)) hFm
    have hLt : Tendsto (fun n => ∫⁻ ω, f n (t,ω) ∂P) atTop (𝓝 0) := by
      simpa only [f,Q,e,neg_mul] using hL t ht
    rw [hLt.liminf_eq] at hx
    exact (lintegral_eq_zero_iff (Measurable.liminf hFm)).mp (le_antisymm hx bot_le)
  have hswap : ∀ᵐ ω ∂P, ∀ᵐ t ∂μ, liminf (fun n => f n (t,ω)) atTop = 0 :=
    by
      have hm' : MeasurableSet {z : ℝ × Ω | liminf (fun n => f n z) atTop = 0} :=
        measurableSet_eq_fun (Measurable.liminf hm) measurable_const
      exact (Measure.ae_ae_comm hm').mp hzero
  filter_upwards [hM,hswap] with ω hω hω0
  have hD := ae_mono (Measure.restrict_le_self (s := Ioi (0 : ℝ))) hω.ae_hasDerivAt
  filter_upwards [hD,hω0] with t ht hzero'
  have ht0 : 0 ≤ deriv (fun t => S t ω) t := hω.deriv_nonneg
  let d := deriv (fun t => S t ω) t
  have he0 (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have he' : Tendsto e atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htend : Tendsto (fun n => t + e n) atTop (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => ?_⟩
    · simpa only [add_zero] using he'.const_add t
    · exact ne_of_gt (lt_add_of_pos_right _ (he0 n))
  have hdt : HasDerivAt (fun t => S t ω) d t := by dsimp [d]; rw [ht.deriv]; exact ht
  have hT := (hasDerivAt_iff_tendsto_slope.mp hdt).comp htend
  have hQ : Tendsto (fun n => Q n (t,ω)) atTop (𝓝 d) := by
    refine hT.congr (fun n => ?_)
    rw [Function.comp_apply,slope_fun_def_field]
    change (S (t+e n) ω-S t ω)/(t+e n-t) = Q n (t,ω)
    rw [add_sub_cancel_left]
    dsimp [Q,e]
    field_simp
    <;> ring
  have hE : Tendsto (fun n => f n (t,ω)) atTop (𝓝 (ENNReal.ofReal (1-Real.exp (-d)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hQ.neg.rexp.const_sub 1)
  have hh : ENNReal.ofReal (1-Real.exp (-d)) = 0 := hE.liminf_eq.symm.trans hzero'
  have hdz : d = 0 := by
    by_contra hd
    have hp : 0 < d := lt_of_le_of_ne ht0 (Ne.symm hd)
    have he : Real.exp (-d) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hp)
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr he)).ne' hh
  exact hdz ▸ hdt
