-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.branching_time_map
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T22:13:48.581215+00:00
-- url     : https://prove2.me/submissions/f40f0aa5-7b6e-4a53-82bb-0d0cd90ea405

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Theorems.hex_b7.hex_64.Thm_Kyprianou_Ch10_Grey_branching_psi_c1_on_Ioi
import Theorems.hex_dc.hex_85.Thm_Kyprianou_Ch10_Grey_branching_psi_sign_structure
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- Sign dichotomy for a continuous function on an open interval where it never
vanishes: it is either everywhere positive or everywhere negative. Used by the
time-map divergence lemmas (the absolute value of the integral needs the
integrand to keep one sign) and exported as a conjunct for step B4. -/
private lemma sign_dichotomy (f : ℝ → ℝ) (hf : Continuous f) (p q : ℝ) (hp : p < q)
    (hne : ∀ v ∈ Ioo p q, f v ≠ 0) :
    (∀ v ∈ Ioo p q, 0 < f v) ∨ (∀ v ∈ Ioo p q, f v < 0) := by
  set m := (p + q) / 2 with hm
  have hm_mem : m ∈ Ioo p q := ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne (hne m hm_mem) with hmn | hmp
  · right
    intro v hv
    by_contra hcon
    push_neg at hcon
    have hfv : 0 < f v := lt_of_le_of_ne hcon (Ne.symm (hne v hv))
    rcases lt_trichotomy v m with hvm | rfl | hvm
    · obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Icc' hvm.le hf.continuousOn
        (show (0 : ℝ) ∈ Icc (f m) (f v) from ⟨hmn.le, hfv.le⟩)
      exact hne ξ ⟨lt_of_lt_of_le hv.1 hξ.1, lt_of_le_of_lt hξ.2 hm_mem.2⟩ hξ0
    · exact absurd hfv (not_lt.mpr hmn.le)
    · obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Icc hvm.le hf.continuousOn
        (show (0 : ℝ) ∈ Icc (f m) (f v) from ⟨hmn.le, hfv.le⟩)
      exact hne ξ ⟨lt_of_lt_of_le hm_mem.1 hξ.1, lt_of_le_of_lt hξ.2 hv.2⟩ hξ0
  · left
    intro v hv
    by_contra hcon
    push_neg at hcon
    have hfv : f v < 0 := lt_of_le_of_ne hcon (hne v hv)
    rcases lt_trichotomy v m with hvm | rfl | hvm
    · obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Icc hvm.le hf.continuousOn
        (show (0 : ℝ) ∈ Icc (f v) (f m) from ⟨hfv.le, hmp.le⟩)
      exact hne ξ ⟨lt_of_lt_of_le hv.1 hξ.1, lt_of_le_of_lt hξ.2 hm_mem.2⟩ hξ0
    · exact absurd hfv (not_lt.mpr hmp.le)
    · obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Icc' hvm.le hf.continuousOn
        (show (0 : ℝ) ∈ Icc (f v) (f m) from ⟨hfv.le, hmp.le⟩)
      exact hne ξ ⟨lt_of_lt_of_le hm_mem.1 hξ.1, lt_of_le_of_lt hξ.2 hv.2⟩ hξ0

/-- Time-map basics on one nonvanishing interval: `1/f` is continuous, the
primitive `Φ(w) = ∫_a^w dq/f(q)` has derivative `1/f(v)` at every point of the
interval, is strictly monotone with the sign of `f`, and maps the interval
onto the interval between its endpoint values (so `Φ` is a homeomorphism onto
its image). -/
private lemma time_map_basic (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) (hab : a ≤ b)
    (hne : ∀ q ∈ Icc a b, f q ≠ 0) :
    ContinuousOn (fun q => (f q)⁻¹) (Icc a b) ∧
    (∀ v ∈ Icc a b, HasDerivAt (fun w => ∫ q in a..w, (f q)⁻¹) (f v)⁻¹ v) ∧
    ((∀ q ∈ Ioo a b, 0 < f q) →
      StrictMonoOn (fun w => ∫ q in a..w, (f q)⁻¹) (Icc a b)) ∧
    ((∀ q ∈ Ioo a b, f q < 0) →
      StrictAntiOn (fun w => ∫ q in a..w, (f q)⁻¹) (Icc a b)) ∧
    ((∀ q ∈ Ioo a b, 0 < f q) →
      (fun w => ∫ q in a..w, (f q)⁻¹) '' Icc a b = Icc 0 (∫ q in a..b, (f q)⁻¹)) ∧
    ((∀ q ∈ Ioo a b, f q < 0) →
      (fun w => ∫ q in a..w, (f q)⁻¹) '' Icc a b = Icc (∫ q in a..b, (f q)⁻¹) 0) := by
  have hcontI : ContinuousOn (fun q => (f q)⁻¹) (Icc a b) := hf.continuousOn.inv₀ hne
  have hderiv : ∀ v ∈ Icc a b, HasDerivAt (fun w => ∫ q in a..w, (f q)⁻¹) (f v)⁻¹ v := by
    intro v hv
    have hmeas : StronglyMeasurableAtFilter (fun q => (f q)⁻¹) (𝓝 v) volume := by
      apply ContinuousAt.stronglyMeasurableAtFilter (s := {q | f q ≠ 0})
        (isOpen_compl_singleton.preimage hf) _ v (hne v hv)
      intro x hx
      exact (hf.continuousAt (x := x)).inv₀ hx
    refine intervalIntegral.integral_hasDerivAt_right ?_ hmeas ?_
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hv.1]
      exact hcontI.mono (Icc_subset_Icc le_rfl hv.2)
    · exact hf.continuousAt.inv₀ (hne v hv)
  have hcontPhi : ContinuousOn (fun w => ∫ q in a..w, (f q)⁻¹) (Icc a b) := by
    intro v hv
    exact (hderiv v hv).continuousAt.continuousWithinAt
  have hderivPhi : ∀ v ∈ Ioo a b, deriv (fun w => ∫ q in a..w, (f q)⁻¹) v = (f v)⁻¹ := by
    intro v hv
    exact (hderiv v ⟨hv.1.le, hv.2.le⟩).deriv
  refine ⟨hcontI, hderiv, ?_, ?_, ?_, ?_⟩
  · intro hpos
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hcontPhi
    intro x hx
    rw [interior_Icc] at hx
    rw [hderivPhi x hx]
    exact inv_pos.mpr (hpos x hx)
  · intro hneg
    apply strictAntiOn_of_deriv_neg (convex_Icc a b) hcontPhi
    intro x hx
    rw [interior_Icc] at hx
    rw [hderivPhi x hx]
    exact inv_lt_zero'.mpr (hneg x hx)
  · intro hpos
    have hmono : StrictMonoOn (fun w => ∫ q in a..w, (f q)⁻¹) (Icc a b) :=
      strictMonoOn_of_deriv_pos (convex_Icc a b) hcontPhi (fun x hx => by
        rw [interior_Icc] at hx
        rw [hderivPhi x hx]
        exact inv_pos.mpr (hpos x hx))
    apply Set.Subset.antisymm
    · rintro y ⟨w, hw, rfl⟩
      have h1 : (∫ q in a..a, (f q)⁻¹) ≤ ∫ q in a..w, (f q)⁻¹ :=
        hmono.monotoneOn ⟨le_refl a, hab⟩ hw hw.1
      have h2 : (∫ q in a..w, (f q)⁻¹) ≤ ∫ q in a..b, (f q)⁻¹ :=
        hmono.monotoneOn hw ⟨hab, le_refl b⟩ hw.2
      rw [intervalIntegral.integral_same] at h1
      exact ⟨h1, h2⟩
    · have h := intermediate_value_Icc hab hcontPhi
      rw [intervalIntegral.integral_same] at h
      exact h
  · intro hneg
    have hanti : StrictAntiOn (fun w => ∫ q in a..w, (f q)⁻¹) (Icc a b) :=
      strictAntiOn_of_deriv_neg (convex_Icc a b) hcontPhi (fun x hx => by
        rw [interior_Icc] at hx
        rw [hderivPhi x hx]
        exact inv_lt_zero'.mpr (hneg x hx))
    apply Set.Subset.antisymm
    · rintro y ⟨w, hw, rfl⟩
      have h1 : (∫ q in a..b, (f q)⁻¹) ≤ ∫ q in a..w, (f q)⁻¹ :=
        hanti.antitoneOn hw ⟨hab, le_refl b⟩ hw.2
      have h2 : (∫ q in a..w, (f q)⁻¹) ≤ ∫ q in a..a, (f q)⁻¹ :=
        hanti.antitoneOn ⟨le_refl a, hab⟩ hw hw.1
      rw [intervalIntegral.integral_same] at h2
      exact ⟨h1, h2⟩
    · have h := intermediate_value_Icc' hab hcontPhi
      rw [intervalIntegral.integral_same] at h
      exact h

/-- Divergence of the time map at a right-hand endpoint `r`: if `f` never
vanishes on `(r, c)` and `|f(q)| ≤ L (q - r)` there, then
`|∫_v^c dq/f(q)| → ∞` as `v → r⁺`, by comparison with the logarithmic
integral `∫_v^c dq/(L(q-r)) = L⁻¹ (log (c-r) - log (v-r))`. -/
private lemma time_map_div_right (f : ℝ → ℝ) (hf : Continuous f) (r c L : ℝ)
    (hrc : r < c) (hL : 0 < L)
    (hne : ∀ q ∈ Ioc r c, f q ≠ 0)
    (hbound : ∀ q ∈ Ioo r c, |f q| ≤ L * (q - r)) :
    Tendsto (fun v => |∫ q in v..c, (f q)⁻¹|) (𝓝[>] r) atTop := by
  have hlogint : ∀ v : ℝ, r < v → v < c →
      (∫ q in v..c, (L * (q - r))⁻¹) = L⁻¹ * (Real.log (c - r) - Real.log (v - r)) := by
    intro v hv1 hv2
    have hcongr : (∫ q in v..c, (L * (q - r))⁻¹) = ∫ q in v..c, L⁻¹ * (q - r)⁻¹ := by
      apply intervalIntegral.integral_congr
      intro q _
      show (L * (q - r))⁻¹ = L⁻¹ * (q - r)⁻¹
      rw [mul_inv]
    rw [hcongr]
    rw [show (∫ q in v..c, L⁻¹ * (q - r)⁻¹) = L⁻¹ * ∫ q in v..c, (q - r)⁻¹ from
      by simpa only [smul_eq_mul] using
        intervalIntegral.integral_const_mul (L⁻¹) (fun q => (q - r)⁻¹)]
    rw [intervalIntegral.integral_comp_sub_right]
    rw [integral_inv_of_pos (sub_pos.mpr hv1)
      (sub_pos.mpr (lt_trans hv1 hv2))]
    rw [Real.log_div (sub_ne_zero.mpr (lt_trans hv1 hv2).ne')
      (sub_ne_zero.mpr hv1.ne')]
  have hsub : Tendsto (fun v : ℝ => v - r) (𝓝[>] r) (𝓝[>] 0) := by
    have h1 : Tendsto (fun v : ℝ => v - r) (𝓝 r) (𝓝 0) := by
      simpa using (continuous_sub_right r).tendsto r
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun v => v - r)
      (h1.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (fun v (hv : r < v) => sub_pos.mpr hv))
  have hlog : Tendsto (fun v : ℝ => Real.log (v - r)) (𝓝[>] r) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hsub
  have hcmp : Tendsto (fun v : ℝ => L⁻¹ * (Real.log (c - r) - Real.log (v - r)))
      (𝓝[>] r) atTop := by
    have h2 : Tendsto (fun v : ℝ => Real.log (c - r) - Real.log (v - r)) (𝓝[>] r) atTop := by
      have h3 := tendsto_atTop_add_const_left (𝓝[>] r) (Real.log (c - r))
        (tendsto_neg_atBot_atTop.comp hlog)
      simpa [sub_eq_add_neg] using h3
    exact h2.const_mul_atTop (inv_pos.mpr hL)
  apply tendsto_atTop_mono' _ _ hcmp
  filter_upwards [Ioo_mem_nhdsGT hrc] with v hv
  have hvI : Icc v c ⊆ Ioc r c := by
    intro q hq
    exact ⟨lt_of_lt_of_le hv.1 hq.1, hq.2⟩
  have hcontI : ContinuousOn (fun q => (f q)⁻¹) (Icc v c) :=
    hf.continuousOn.inv₀ (fun q hq => hne q (hvI hq))
  have hIntg : IntervalIntegrable (fun q => (f q)⁻¹) volume v c := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hv.2.le]
    exact hcontI
  have hcontL : ContinuousOn (fun q => (L * (q - r))⁻¹) (Icc v c) := by
    apply ContinuousOn.inv₀
    · exact (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
    · intro q hq
      exact mul_ne_zero hL.ne' (sub_ne_zero.mpr (lt_of_lt_of_le hv.1 hq.1).ne')
  have hIntL : IntervalIntegrable (fun q => (L * (q - r))⁻¹) volume v c := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hv.2.le]
    exact hcontL
  have hnonneg : 0 ≤ ∫ q in v..c, (L * (q - r))⁻¹ := by
    rw [hlogint v hv.1 hv.2]
    exact mul_nonneg (inv_nonneg.mpr hL.le) (sub_nonneg.mpr
      (Real.log_le_log (sub_pos.mpr hv.1) (sub_le_sub_right hv.2.le r)))
  rcases sign_dichotomy f hf r c hrc (fun q hq => hne q ⟨hq.1, hq.2.le⟩) with hpos | hneg
  · have hmono : (∫ q in v..c, (L * (q - r))⁻¹) ≤ ∫ q in v..c, (f q)⁻¹ := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hv.2.le hIntL hIntg
      intro q hq
      have hqpos : 0 < f q := hpos q ⟨lt_trans hv.1 hq.1, hq.2⟩
      have hqL : 0 < L * (q - r) := mul_pos hL (sub_pos.mpr (lt_trans hv.1 hq.1))
      have hb := hbound q ⟨lt_trans hv.1 hq.1, hq.2⟩
      rw [abs_of_pos hqpos] at hb
      simpa only [one_div] using one_div_le_one_div_of_le hqpos hb
    rw [abs_of_nonneg (le_trans hnonneg hmono)]
    rw [hlogint v hv.1 hv.2] at hmono
    exact hmono
  · have hIntN : IntervalIntegrable (fun q => (-(L * (q - r))⁻¹)) volume v c := hIntL.neg
    have hmono : (∫ q in v..c, (f q)⁻¹) ≤ ∫ q in v..c, (-(L * (q - r))⁻¹) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hv.2.le hIntg hIntN
      intro q hq
      have hqneg : f q < 0 := hneg q ⟨lt_trans hv.1 hq.1, hq.2⟩
      have hqL : 0 < L * (q - r) := mul_pos hL (sub_pos.mpr (lt_trans hv.1 hq.1))
      have hb := hbound q ⟨lt_trans hv.1 hq.1, hq.2⟩
      rw [abs_of_neg hqneg] at hb
      have h1 : (L * (q - r))⁻¹ ≤ (-f q)⁻¹ := by
        simpa only [one_div] using one_div_le_one_div_of_le (neg_pos.mpr hqneg) hb
      have h2 : (f q)⁻¹ = -(-f q)⁻¹ := by rw [inv_neg, neg_neg]
      rw [h2]
      exact neg_le_neg h1
    rw [intervalIntegral.integral_neg] at hmono
    have habs : |∫ q in v..c, (f q)⁻¹| = -(∫ q in v..c, (f q)⁻¹) :=
      abs_of_nonpos (le_trans hmono (neg_nonpos.mpr hnonneg))
    rw [hlogint v hv.1 hv.2] at hmono
    rw [habs]
    linarith

/-- Divergence of the time map at a left-hand endpoint `r`: mirror of
`time_map_div_right`, with `|f(q)| ≤ L (r - q)` on `(c, r)`. -/
private lemma time_map_div_left (f : ℝ → ℝ) (hf : Continuous f) (r c L : ℝ)
    (hcr : c < r) (hL : 0 < L)
    (hne : ∀ q ∈ Ico c r, f q ≠ 0)
    (hbound : ∀ q ∈ Ioo c r, |f q| ≤ L * (r - q)) :
    Tendsto (fun v => |∫ q in c..v, (f q)⁻¹|) (𝓝[<] r) atTop := by
  have hlogint : ∀ v : ℝ, c < v → v < r →
      (∫ q in c..v, (L * (r - q))⁻¹) = L⁻¹ * (Real.log (r - c) - Real.log (r - v)) := by
    intro v hv1 hv2
    have hcongr : (∫ q in c..v, (L * (r - q))⁻¹) = ∫ q in c..v, L⁻¹ * (r - q)⁻¹ := by
      apply intervalIntegral.integral_congr
      intro q _
      show (L * (r - q))⁻¹ = L⁻¹ * (r - q)⁻¹
      rw [mul_inv]
    rw [hcongr]
    rw [show (∫ q in c..v, L⁻¹ * (r - q)⁻¹) = L⁻¹ * ∫ q in c..v, (r - q)⁻¹ from
      by simpa only [smul_eq_mul] using
        intervalIntegral.integral_const_mul (L⁻¹) (fun q => (r - q)⁻¹)]
    rw [intervalIntegral.integral_comp_sub_left]
    rw [integral_inv_of_pos (sub_pos.mpr hv2)
      (sub_pos.mpr (lt_trans hv1 hv2))]
    rw [Real.log_div (sub_ne_zero.mpr (lt_trans hv1 hv2).ne')
      (sub_ne_zero.mpr hv2.ne')]
  have hsub : Tendsto (fun v : ℝ => r - v) (𝓝[<] r) (𝓝[>] 0) := by
    have h1 : Tendsto (fun v : ℝ => r - v) (𝓝 r) (𝓝 0) := by
      have h : Continuous (fun v : ℝ => r - v) := continuous_const.sub continuous_id
      simpa using h.tendsto r
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun v => r - v)
      (h1.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (fun v (hv : v < r) => sub_pos.mpr hv))
  have hlog : Tendsto (fun v : ℝ => Real.log (r - v)) (𝓝[<] r) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hsub
  have hcmp : Tendsto (fun v : ℝ => L⁻¹ * (Real.log (r - c) - Real.log (r - v)))
      (𝓝[<] r) atTop := by
    have h2 : Tendsto (fun v : ℝ => Real.log (r - c) - Real.log (r - v)) (𝓝[<] r) atTop := by
      have h3 := tendsto_atTop_add_const_left (𝓝[<] r) (Real.log (r - c))
        (tendsto_neg_atBot_atTop.comp hlog)
      simpa [sub_eq_add_neg] using h3
    exact h2.const_mul_atTop (inv_pos.mpr hL)
  apply tendsto_atTop_mono' _ _ hcmp
  filter_upwards [Ioo_mem_nhdsLT hcr] with v hv
  have hvI : Icc c v ⊆ Ico c r := by
    intro q hq
    exact ⟨hq.1, lt_of_le_of_lt hq.2 hv.2⟩
  have hcontI : ContinuousOn (fun q => (f q)⁻¹) (Icc c v) :=
    hf.continuousOn.inv₀ (fun q hq => hne q (hvI hq))
  have hIntg : IntervalIntegrable (fun q => (f q)⁻¹) volume c v := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hv.1.le]
    exact hcontI
  have hcontL : ContinuousOn (fun q => (L * (r - q))⁻¹) (Icc c v) := by
    apply ContinuousOn.inv₀
    · exact (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
    · intro q hq
      exact mul_ne_zero hL.ne' (sub_ne_zero.mpr (lt_of_le_of_lt hq.2 hv.2).ne')
  have hIntL : IntervalIntegrable (fun q => (L * (r - q))⁻¹) volume c v := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hv.1.le]
    exact hcontL
  have hnonneg : 0 ≤ ∫ q in c..v, (L * (r - q))⁻¹ := by
    rw [hlogint v hv.1 hv.2]
    exact mul_nonneg (inv_nonneg.mpr hL.le) (sub_nonneg.mpr
      (Real.log_le_log (sub_pos.mpr hv.2) (sub_le_sub_left hv.1.le r)))
  rcases sign_dichotomy f hf c r hcr (fun q hq => hne q ⟨hq.1.le, hq.2⟩) with hpos | hneg
  · have hmono : (∫ q in c..v, (L * (r - q))⁻¹) ≤ ∫ q in c..v, (f q)⁻¹ := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hv.1.le hIntL hIntg
      intro q hq
      have hqpos : 0 < f q := hpos q ⟨hq.1, lt_trans hq.2 hv.2⟩
      have hqL : 0 < L * (r - q) := mul_pos hL (sub_pos.mpr (lt_trans hq.2 hv.2))
      have hb := hbound q ⟨hq.1, lt_trans hq.2 hv.2⟩
      rw [abs_of_pos hqpos] at hb
      simpa only [one_div] using one_div_le_one_div_of_le hqpos hb
    rw [abs_of_nonneg (le_trans hnonneg hmono)]
    rw [hlogint v hv.1 hv.2] at hmono
    exact hmono
  · have hIntN : IntervalIntegrable (fun q => (-(L * (r - q))⁻¹)) volume c v := hIntL.neg
    have hmono : (∫ q in c..v, (f q)⁻¹) ≤ ∫ q in c..v, (-(L * (r - q))⁻¹) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hv.1.le hIntg hIntN
      intro q hq
      have hqneg : f q < 0 := hneg q ⟨hq.1, lt_trans hq.2 hv.2⟩
      have hqL : 0 < L * (r - q) := mul_pos hL (sub_pos.mpr (lt_trans hq.2 hv.2))
      have hb := hbound q ⟨hq.1, lt_trans hq.2 hv.2⟩
      rw [abs_of_neg hqneg] at hb
      have h1 : (L * (r - q))⁻¹ ≤ (-f q)⁻¹ := by
        simpa only [one_div] using one_div_le_one_div_of_le (neg_pos.mpr hqneg) hb
      have h2 : (f q)⁻¹ = -(-f q)⁻¹ := by rw [inv_neg, neg_neg]
      rw [h2]
      exact neg_le_neg h1
    rw [intervalIntegral.integral_neg] at hmono
    have habs : |∫ q in c..v, (f q)⁻¹| = -(∫ q in c..v, (f q)⁻¹) :=
      abs_of_nonpos (le_trans hmono (neg_nonpos.mpr hnonneg))
    rw [hlogint v hv.1 hv.2] at hmono
    rw [habs]
    linarith

/-- B3: the time map `Φ(v) = ∫ dq/f(q)` for the branching mechanism
`f(v) = ψ(T, v)`, and its divergence at every root endpoint.
CORRECTION (falsify-first): the decomposition's draft claim (3) — "∫₀ dq/f = ∞
when killing = 0" — is FALSE as stated. Countermodel (40 dps, falsify.py):
`ν(dz) = z^{-3/2} dz` on `[1,∞)`, killing = 0, drift = 0, `σ = 0` gives
`ψ(q) ~ -2√π · √q`, so `∫₀¹ dq/|ψ(q)|` converges to a finite limit
(≈ 0.79) and no linear bound `|ψ(q)| ≤ c·q` holds near 0. What is true, and
what is published here, is the honest case split:
- (2R)/(2L): at a root `r > 0` the time map always diverges, by the B1
  local-Lipschitz bound `|f(q)| ≤ L|q - r|`;
- (3a): at `r = 0` it diverges UNDER the linear-bound hypothesis
  `|f(q)| ≤ c·q` on `(0, δ]` (holds in the Feller and pure-drift models);
- (3b): when `f(0) ≠ 0` (killing > 0) the time map extends continuously to 0
  with a finite value instead.
The remaining sub-case — `f(0) = 0` with no linear bound, where `Φ(0+)` is
finite (the `√q` countermodel) — is NOT claimed here; step B4 must handle it
as the finite-time-arrival case. Conjunct (4) is B2's named remaining
sub-step (c): on any tail where `f < 0`, `1/f` is not integrable, by
comparison with `1/(A + Bq)` from B2's linear lower bound. -/
theorem solution (T : Mechanism.Parameters) :
    (∀ a b : ℝ, 0 < a → a ≤ b →
      (∀ q ∈ Icc a b, Mechanism.psi T (Real.toNNReal q) ≠ 0) →
      ContinuousOn (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹) (Icc a b) ∧
      (∀ v ∈ Icc a b, HasDerivAt
        (fun w => ∫ q in a..w, (Mechanism.psi T (Real.toNNReal q))⁻¹)
        (Mechanism.psi T (Real.toNNReal v))⁻¹ v) ∧
      ((∀ q ∈ Ioo a b, 0 < Mechanism.psi T (Real.toNNReal q)) →
        StrictMonoOn (fun w => ∫ q in a..w, (Mechanism.psi T (Real.toNNReal q))⁻¹)
          (Icc a b)) ∧
      ((∀ q ∈ Ioo a b, Mechanism.psi T (Real.toNNReal q) < 0) →
        StrictAntiOn (fun w => ∫ q in a..w, (Mechanism.psi T (Real.toNNReal q))⁻¹)
          (Icc a b)) ∧
      ((∀ q ∈ Ioo a b, 0 < Mechanism.psi T (Real.toNNReal q)) →
        (fun w => ∫ q in a..w, (Mechanism.psi T (Real.toNNReal q))⁻¹) '' Icc a b =
          Icc 0 (∫ q in a..b, (Mechanism.psi T (Real.toNNReal q))⁻¹)) ∧
      ((∀ q ∈ Ioo a b, Mechanism.psi T (Real.toNNReal q) < 0) →
        (fun w => ∫ q in a..w, (Mechanism.psi T (Real.toNNReal q))⁻¹) '' Icc a b =
          Icc (∫ q in a..b, (Mechanism.psi T (Real.toNNReal q))⁻¹) 0)) ∧
    (∀ p q : ℝ, 0 < p → p < q →
      (∀ v ∈ Ioo p q, Mechanism.psi T (Real.toNNReal v) ≠ 0) →
      (∀ v ∈ Ioo p q, 0 < Mechanism.psi T (Real.toNNReal v)) ∨
      (∀ v ∈ Ioo p q, Mechanism.psi T (Real.toNNReal v) < 0)) ∧
    (∀ r δ : ℝ, 0 < r → 0 < δ → Mechanism.psi T (Real.toNNReal r) = 0 →
      (∀ q ∈ Ioo r (r + δ), Mechanism.psi T (Real.toNNReal q) ≠ 0) →
      Tendsto (fun v => |∫ q in v..(r + δ / 2), (Mechanism.psi T (Real.toNNReal q))⁻¹|)
        (𝓝[>] r) atTop) ∧
    (∀ r δ : ℝ, 0 < δ → δ < r → Mechanism.psi T (Real.toNNReal r) = 0 →
      (∀ q ∈ Ioo (r - δ) r, Mechanism.psi T (Real.toNNReal q) ≠ 0) →
      Tendsto (fun v => |∫ q in (r - δ / 2)..v, (Mechanism.psi T (Real.toNNReal q))⁻¹|)
        (𝓝[<] r) atTop) ∧
    (∀ δ : ℝ, 0 < δ → Mechanism.psi T (Real.toNNReal 0) = 0 →
      (∀ q ∈ Ioo 0 δ, Mechanism.psi T (Real.toNNReal q) ≠ 0) →
      (∃ c : ℝ, 0 < c ∧ ∀ q ∈ Ioc 0 δ, |Mechanism.psi T (Real.toNNReal q)| ≤ c * q) →
      Tendsto (fun v => |∫ q in v..(δ / 2), (Mechanism.psi T (Real.toNNReal q))⁻¹|)
        (𝓝[>] 0) atTop) ∧
    (∀ δ : ℝ, 0 < δ → Mechanism.psi T (Real.toNNReal 0) ≠ 0 →
      (∀ q ∈ Ioo 0 δ, Mechanism.psi T (Real.toNNReal q) ≠ 0) →
      Tendsto (fun v => ∫ q in v..(δ / 2), (Mechanism.psi T (Real.toNNReal q))⁻¹)
        (𝓝[>] 0) (𝓝 (∫ q in 0..(δ / 2), (Mechanism.psi T (Real.toNNReal q))⁻¹))) ∧
    (∀ M : ℝ, 0 < M → (∀ q : ℝ, M ≤ q → Mechanism.psi T (Real.toNNReal q) < 0) →
      ¬ IntegrableOn (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹) (Ioi M) volume) := by
  obtain ⟨hint, hcontpsi, hconv⟩ :=
    Kyprianou.Ch10.Grey.branching_psi_continuous_convex T
  obtain ⟨hderiv, hcontderiv⟩ := Kyprianou.Ch10.Grey.branching_psi_c1_on_Ioi T
  obtain ⟨_, _, _, _, hlin⟩ := Kyprianou.Ch10.Grey.branching_psi_sign_structure T
  have htoNN : Continuous Real.toNNReal := by
    rw [show Real.toNNReal = fun x : ℝ => ⟨max x 0, le_max_right x 0⟩ from rfl]
    exact Continuous.subtype_mk (continuous_id.max continuous_const)
      (fun x => le_max_right x 0)
  have hcont : Continuous (fun v : ℝ => Mechanism.psi T (Real.toNNReal v)) :=
    hcontpsi.comp htoNN
  -- Local Lipschitz bound for `f` from B1 (derivative continuous on `(0,∞)`,
  -- hence bounded on compacts; mean value theorem).
  have hlip : ∀ a b : ℝ, 0 < a → a ≤ b → ∃ L : ℝ, 0 ≤ L ∧
      ∀ q ∈ Icc a b, ∀ x ∈ Icc a b,
        |Mechanism.psi T (Real.toNNReal q) - Mechanism.psi T (Real.toNNReal x)|
          ≤ L * |q - x| := by
    intro a b ha hab
    set g : ℝ → ℝ := fun v => -T.drift + (T.gaussianVariance : ℝ) * v +
        ∫ z : ℝ≥0, (-(z : ℝ) * Real.exp (-v * (z : ℝ))
          + (if z < 1 then (z : ℝ) else 0)) ∂ T.jumps with hg
    have hgcont : ContinuousOn (fun q => ‖g q‖) (Icc a b) := by
      apply ContinuousOn.norm
      apply hcontderiv.mono
      intro x hx
      exact lt_of_lt_of_le ha hx.1
    obtain ⟨x₀, hx₀, hx₀max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨a, left_mem_Icc.mpr hab⟩ hgcont
    refine ⟨‖g x₀‖, norm_nonneg _, ?_⟩
    intro q hq x hx
    have hdiff : ∀ y ∈ Icc a b, DifferentiableAt ℝ
        (fun v => Mechanism.psi T (Real.toNNReal v)) y := by
      intro y hy
      exact (hderiv y (lt_of_lt_of_le ha hy.1)).differentiableAt
    have hbound : ∀ y ∈ Icc a b,
        ‖deriv (fun v => Mechanism.psi T (Real.toNNReal v)) y‖ ≤ ‖g x₀‖ := by
      intro y hy
      rw [(hderiv y (lt_of_lt_of_le ha hy.1)).deriv]
      exact (eventually_principal.mp hx₀max) y hy
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := Icc a b)
      hdiff hbound (convex_Icc a b) hx hq
    simpa [Real.norm_eq_abs] using h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hab hne
    exact time_map_basic (fun v => Mechanism.psi T (Real.toNNReal v)) hcont a b hab hne
  · intro p q hp hq hne
    exact sign_dichotomy (fun v => Mechanism.psi T (Real.toNNReal v)) hcont p q hq hne
  · intro r δ hr hδ hr0 hne
    obtain ⟨L, hL0, hLip⟩ := hlip r (r + δ / 2) hr (by linarith)
    have hLpos : 0 < L := by
      rcases eq_or_lt_of_le hL0 with hL0' | hLpos
      · exfalso
        have hq0 : Mechanism.psi T (Real.toNNReal (r + δ / 4)) = 0 := by
          have h := hLip (r + δ / 4) ⟨by linarith, by linarith⟩ r ⟨le_refl r, by linarith⟩
          rw [← hL0', hr0] at h
          have h2 : Mechanism.psi T (Real.toNNReal (r + δ / 4)) - 0 = 0 := by
            have habs := abs_nonneg (Mechanism.psi T (Real.toNNReal (r + δ / 4)) - 0)
            simp only [zero_mul] at h
            exact abs_eq_zero.mp (le_antisymm h habs)
          simpa using h2
        exact hne (r + δ / 4) ⟨by linarith, by linarith⟩ hq0
      · exact hLpos
    apply time_map_div_right (fun v => Mechanism.psi T (Real.toNNReal v)) hcont
      r (r + δ / 2) L
    · linarith
    · exact hLpos
    · intro q hq
      exact hne q ⟨hq.1, lt_of_le_of_lt hq.2 (by linarith : r + δ / 2 < r + δ)⟩
    · intro q hq
      have h := hLip q ⟨hq.1.le, hq.2.le⟩ r ⟨le_refl r, by linarith⟩
      rw [hr0, sub_zero, abs_of_pos (sub_pos.mpr hq.1)] at h
      exact h
  · intro r δ hδ hδr hr0 hne
    obtain ⟨L, hL0, hLip⟩ := hlip (r - δ / 2) r (by linarith) (by linarith)
    have hLpos : 0 < L := by
      rcases eq_or_lt_of_le hL0 with hL0' | hLpos
      · exfalso
        have hq0 : Mechanism.psi T (Real.toNNReal (r - δ / 4)) = 0 := by
          have h := hLip (r - δ / 4) ⟨by linarith, by linarith⟩ r ⟨by linarith, le_refl r⟩
          rw [← hL0', hr0] at h
          have h2 : Mechanism.psi T (Real.toNNReal (r - δ / 4)) - 0 = 0 := by
            have habs := abs_nonneg (Mechanism.psi T (Real.toNNReal (r - δ / 4)) - 0)
            simp only [zero_mul] at h
            exact abs_eq_zero.mp (le_antisymm h habs)
          simpa using h2
        exact hne (r - δ / 4) ⟨by linarith, by linarith⟩ hq0
      · exact hLpos
    apply time_map_div_left (fun v => Mechanism.psi T (Real.toNNReal v)) hcont
      r (r - δ / 2) L
    · linarith
    · exact hLpos
    · intro q hq
      exact hne q ⟨lt_of_lt_of_le (by linarith : r - δ < r - δ / 2) hq.1, hq.2⟩
    · intro q hq
      have h := hLip q ⟨hq.1.le, hq.2.le⟩ r ⟨by linarith, le_refl r⟩
      rw [hr0, sub_zero, abs_of_neg (sub_neg.mpr hq.2), neg_sub] at h
      exact h
  · intro δ hδ h0 hne ⟨c, hc0, hbound⟩
    apply time_map_div_right (fun v => Mechanism.psi T (Real.toNNReal v)) hcont
      0 (δ / 2) c
    · linarith
    · exact hc0
    · intro q hq
      exact hne q ⟨hq.1, lt_of_le_of_lt hq.2 (by linarith : δ / 2 < δ)⟩
    · intro q hq
      have h := hbound q ⟨hq.1, le_trans hq.2.le (by linarith : δ / 2 ≤ δ)⟩
      simpa using h
  · intro δ hδ h0 hne
    have hcontI : ContinuousOn (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
        (Icc 0 (δ / 2)) := by
      apply hcont.continuousOn.inv₀
      intro q hq
      rcases eq_or_lt_of_le hq.1 with h0q | h0q
      · rw [← h0q]
        exact h0
      · exact hne q ⟨h0q, lt_of_le_of_lt hq.2 (by linarith : δ / 2 < δ)⟩
    have hInt : IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
        volume 0 (δ / 2) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ δ / 2)]
      exact hcontI
    have hmeas : StronglyMeasurableAtFilter
        (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹) (𝓝 0) volume := by
      apply ContinuousAt.stronglyMeasurableAtFilter
        (s := {q | Mechanism.psi T (Real.toNNReal q) ≠ 0})
        (isOpen_compl_singleton.preimage hcont) _ 0 h0
      intro x hx
      exact (hcont.continuousAt (x := x)).inv₀ hx
    have hderiv := intervalIntegral.integral_hasDerivAt_left hInt hmeas
      ((hcont.continuousAt (x := 0)).inv₀ h0)
    exact hderiv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · intro M hM hneg
    intro hIntg
    set A : ℝ := (T.killing : ℝ) + (T.jumps (Ici (1 : ℝ≥0))).toReal with hAdef
    set B : ℝ := |T.drift| with hBdef
    have hA0 : 0 ≤ A := add_nonneg (NNReal.coe_nonneg _) ENNReal.toReal_nonneg
    have hB0 : 0 ≤ B := abs_nonneg _
    have hAM : 0 < A + B * M := by
      by_contra hcon
      push_neg at hcon
      have hsum : A + B * M = 0 :=
        le_antisymm hcon (add_nonneg hA0 (mul_nonneg hB0 hM.le))
      have hAeq : A = 0 := by linarith [hsum, hA0, mul_nonneg hB0 hM.le]
      have hBeq : B * M = 0 := by linarith [hsum, hA0, mul_nonneg hB0 hM.le]
      have hBz : B = 0 := by
        rcases mul_eq_zero.mp hBeq with h | h
        · exact h
        · exact absurd h hM.ne'
      have hlb := hlin M hM.le
      have hlb2 : -(A + B * M) ≤ Mechanism.psi T (Real.toNNReal M) := by
        rw [hAdef, hBdef]
        linarith [hlb]
      rw [hAeq, hBz] at hlb2
      simp at hlb2
      exact absurd (hneg M le_rfl) (not_lt.mpr hlb2)
    have hqpos : ∀ q : ℝ, M ≤ q → 0 < A + B * q := by
      intro q hq
      have hle : A + B * M ≤ A + B * q := by
        have h := mul_le_mul_of_nonneg_left hq hB0
        linarith
      exact lt_of_lt_of_le hAM hle
    have hInt_h : IntegrableOn (fun q => (A + B * q)⁻¹) (Ioi M) volume := by
      apply MeasureTheory.Integrable.mono hIntg _ _
      · exact ((measurable_const.add (measurable_const.mul measurable_id)).inv).aestronglyMeasurable
      · rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
        refine Filter.Eventually.of_forall fun q hq => ?_
        have hqM : M ≤ q := hq.le
        have hfq : Mechanism.psi T (Real.toNNReal q) < 0 := hneg q hqM
        have hlb := hlin q (le_trans hM.le hqM)
        have hbound : -Mechanism.psi T (Real.toNNReal q) ≤ A + B * q := by
          have hlb2 : -(A + B * q) ≤ Mechanism.psi T (Real.toNNReal q) := by
            rw [hAdef, hBdef]
            linarith [hlb]
          linarith
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv,
          abs_of_pos (hqpos q hqM), abs_of_neg hfq]
        simpa only [one_div] using
          one_div_le_one_div_of_le (neg_pos.mpr hfq) hbound
    have htend := MeasureTheory.intervalIntegral_tendsto_integral_Ioi M hInt_h tendsto_id
    have hexp : Tendsto (fun Q => ∫ q in M..Q, (A + B * q)⁻¹) atTop atTop := by
      by_cases hBpos : 0 < B
      · have hlog : Tendsto
            (fun Q => B⁻¹ * (Real.log (Q + A / B) - Real.log (M + A / B))) atTop atTop := by
          have h1 : Tendsto (fun Q : ℝ => Q + A / B) atTop atTop :=
            tendsto_atTop_add_const_right atTop (A / B) tendsto_id
          have h2 := Real.tendsto_log_atTop.comp h1
          have h3 : Tendsto (fun Q : ℝ => Real.log (Q + A / B) - Real.log (M + A / B))
              atTop atTop := by
            have h := tendsto_atTop_add_const_right atTop (-Real.log (M + A / B)) h2
            simpa [sub_eq_add_neg] using h
          exact h3.const_mul_atTop (inv_pos.mpr hBpos)
        refine hlog.congr' ?_
        filter_upwards [eventually_ge_atTop M] with Q hQ
        have hQpos : 0 < Q + A / B :=
          add_pos_of_pos_of_nonneg (lt_of_lt_of_le hM hQ) (div_nonneg hA0 hBpos.le)
        have hMpos : 0 < M + A / B :=
          add_pos_of_pos_of_nonneg hM (div_nonneg hA0 hBpos.le)
        have hcongr : (∫ q in M..Q, (A + B * q)⁻¹) = ∫ q in M..Q, B⁻¹ * (q + A / B)⁻¹ := by
          apply intervalIntegral.integral_congr
          intro q _
          show (A + B * q)⁻¹ = B⁻¹ * (q + A / B)⁻¹
          have heq : A + B * q = B * (q + A / B) := by
            rw [mul_add, mul_comm B (A / B), div_mul_cancel₀ _ hBpos.ne']
            ring
          rw [heq, mul_inv]
        rw [hcongr]
        rw [show (∫ q in M..Q, B⁻¹ * (q + A / B)⁻¹) = B⁻¹ * ∫ q in M..Q, (q + A / B)⁻¹ from
          by simpa only [smul_eq_mul] using
            intervalIntegral.integral_const_mul (B⁻¹) (fun q => (q + A / B)⁻¹)]
        rw [intervalIntegral.integral_comp_add_right]
        rw [integral_inv_of_pos hMpos hQpos]
        rw [Real.log_div hQpos.ne' hMpos.ne']
      · have hBz : B = 0 := le_antisymm (le_of_not_gt hBpos) hB0
        have hApos : 0 < A := by
          have h := hAM
          rw [hBz] at h
          simpa using h
        have hlog : Tendsto (fun Q : ℝ => (Q - M) * A⁻¹) atTop atTop := by
          have h1 : Tendsto (fun Q : ℝ => Q - M) atTop atTop := by
            have h := tendsto_atTop_add_const_right atTop (-M) tendsto_id
            simpa [sub_eq_add_neg] using h
          exact h1.atTop_mul_const (inv_pos.mpr hApos)
        refine hlog.congr' ?_
        filter_upwards [eventually_ge_atTop M] with Q hQ
        have hcongr : (∫ q in M..Q, (A + B * q)⁻¹) = ∫ q in M..Q, A⁻¹ := by
          apply intervalIntegral.integral_congr
          intro q _
          show (A + B * q)⁻¹ = A⁻¹
          rw [hBz]
          simp
        rw [hcongr, intervalIntegral.integral_const]
        simp [smul_eq_mul]
    have hlt := htend.eventually (eventually_lt_nhds (lt_add_one _))
    have hgt : ∀ᶠ Q in atTop, (∫ q in Ioi M, (A + B * q)⁻¹ ∂volume) + 1 <
        ∫ q in M..Q, (A + B * q)⁻¹ :=
      hexp.eventually (eventually_gt_atTop _)
    obtain ⟨Q, hQ1, hQ2⟩ := (hlt.and hgt).exists
    exact absurd (lt_trans hQ2 hQ1) (lt_irrefl _)
