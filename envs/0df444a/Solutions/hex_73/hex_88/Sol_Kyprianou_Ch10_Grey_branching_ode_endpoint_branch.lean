-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.branching_ode_endpoint_branch
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T04:26:02.586621+00:00
-- url     : https://prove2.me/submissions/64a881f6-700f-41d5-9383-566ebb7bc58a

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Theorems.hex_ab.hex_61.Thm_Kyprianou_Ch10_Grey_branching_time_map
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- Step B4b-C of the keystone cumulant-ODE build: the endpoint branch at `θ = 0`
with killing `> 0` (finite right end).

Let `f(q) = psi T (toNNReal q)` and `Φ₀(w) = ∫₀^w dq / f(q)`. On `(0, b)` the
mechanism never vanishes, and the surjectivity hypothesis forces `f < 0`
there: the value `Φ₀(w₁) = -1` at `t = 1` rules out `f > 0`, since then the
integral would be nonnegative (integrability on `[0, w₁]` follows from the
value being `-1 ≠ 0`, as a non-integrable integrand has integral `0`).

The branch is the inverse of `Φ₀`, with `v 0 = 0` pinned explicitly (the
surjectivity witness at `t = 0` need not be `0`: a junk `0` integral at a
non-integrable point would also satisfy `Φ₀(w) = 0`). Away from `0` the proof
mirrors B4a, with the anchor moved from `θ` to a positive `a'`: `Φ₀` is
differentiable at `w` whenever `1/f` is integrable on `[0, a']` for some
`0 < a' < w`, and it strictly decreases on intervals whose left end is
integrable. Continuity of `v` at `0` uses the `t = 1` point `w₁`: for
`w* = min y w₁`, either `1/f` is integrable on `[0, w*]` (then `Φ₀(w*) < 0`
and antitonicity bounds `v s < w*` for `s < -Φ₀(w*)`), or it is not (then
`v s < w*` for every `s`, since `v s ≥ w*` would force integrability).

The derivative at `t = 0` splits on `f(0)`: if `f(0) ≠ 0` then `Φ₀` has
derivative `1/f(0)` at `0` by the fundamental theorem of calculus applied to
`∫₋₁^·` (where `1/f` is continuous, since `f` is constantly `f(0)` left of
`0`), and the slope identity gives `v'(0) = -f(0)`; if `f(0) = 0` then
`1/f → -∞` at `0+`, so the average `Φ₀(w)/w → -∞` along the image of `v`,
which squeezes `v s / s → 0 = -f(0)`. -/
theorem solution (T : Mechanism.Parameters) :
    ∀ (b : ℝ), 0 < b →
      (∀ q ∈ Ioo 0 b, Mechanism.psi T (Real.toNNReal q) ≠ 0) →
      (∀ t : ℝ, 0 ≤ t → ∃ w ∈ Ico 0 b,
        (∫ q in 0..w, (Mechanism.psi T (Real.toNNReal q))⁻¹) = -t) →
      ∃ v : ℝ → ℝ, v 0 = 0 ∧ (∀ t, 0 ≤ t → v t ∈ Ico 0 b) ∧
        (∀ t, 0 ≤ t → HasDerivWithinAt (fun s => v s)
          (-(Mechanism.psi T (Real.toNNReal (v t)))) (Ici 0) t) := by
  classical
  intro b hb hne hsurj
  have hB3 := Kyprianou.Ch10.Grey.branching_time_map T
  obtain ⟨_, hcontpsi, _⟩ :=
    Kyprianou.Ch10.Grey.branching_psi_continuous_convex T
  have htoNN : Continuous Real.toNNReal := by
    rw [show Real.toNNReal = fun x : ℝ => ⟨max x 0, le_max_right x 0⟩ from rfl]
    exact Continuous.subtype_mk (continuous_id.max continuous_const)
      (fun x => le_max_right x 0)
  have hcont : Continuous (fun q : ℝ => Mechanism.psi T (Real.toNNReal q)) :=
    hcontpsi.comp htoNN
  have hpsi0 : Mechanism.psi T 0 = -(T.killing : ℝ) := by
    simp [Mechanism.psi, Mechanism.jumpIntegrand]
  have hf0 : Mechanism.psi T (Real.toNNReal 0) = -(T.killing : ℝ) := by
    rw [Real.toNNReal_zero]; exact hpsi0
  -- The time map anchored at 0.
  set Φ₀ : ℝ → ℝ := fun w => ∫ q in 0..w, (Mechanism.psi T (Real.toNNReal q))⁻¹
    with hΦ_def
  have hΦ0 : Φ₀ 0 = 0 := by
    simp only [hΦ_def]
    exact intervalIntegral.integral_same
  -- A nonzero integral value forces integrability (a non-integrable
  -- integrand has interval integral 0).
  have hInt_of_ne : ∀ w : ℝ, 0 ≤ w → Φ₀ w ≠ 0 →
      IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹) volume 0 w := by
    intro w hw hne'
    by_contra hcon
    apply hne'
    simp only [hΦ_def]
    exact intervalIntegral.integral_undef hcon
  -- The sign of f on (0, b) is negative, forced by Φ₀(w₁) = -1 at t = 1.
  have hsign : ∀ q ∈ Ioo 0 b, Mechanism.psi T (Real.toNNReal q) < 0 := by
    have hdich : (∀ q ∈ Ioo 0 b, 0 < Mechanism.psi T (Real.toNNReal q)) ∨
        (∀ q ∈ Ioo 0 b, Mechanism.psi T (Real.toNNReal q) < 0) := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨⟨q₁, hq₁, hf₁⟩, ⟨q₂, hq₂, hf₂⟩⟩ := hcon
      have hf₁' : Mechanism.psi T (Real.toNNReal q₁) < 0 :=
        lt_of_le_of_ne hf₁ (hne q₁ hq₁)
      have hf₂' : 0 < Mechanism.psi T (Real.toNNReal q₂) :=
        lt_of_le_of_ne' hf₂ (hne q₂ hq₂)
      rcases lt_trichotomy q₁ q₂ with h | h | h
      · have hmem : (0 : ℝ) ∈ Icc (Mechanism.psi T (Real.toNNReal q₁))
            (Mechanism.psi T (Real.toNNReal q₂)) := ⟨hf₁'.le, hf₂'.le⟩
        obtain ⟨r, hr, hfr⟩ :=
          intermediate_value_Icc h.le hcont.continuousOn hmem
        exact hne r ⟨by linarith [hr.1, hq₁.1], by linarith [hr.2, hq₂.2]⟩ hfr
      · subst h
        exact absurd hf₂' (not_lt.mpr hf₁'.le)
      · have hmem : (0 : ℝ) ∈ Icc (Mechanism.psi T (Real.toNNReal q₁))
            (Mechanism.psi T (Real.toNNReal q₂)) := ⟨hf₁'.le, hf₂'.le⟩
        obtain ⟨r, hr, hfr⟩ :=
          intermediate_value_Icc' h.le hcont.continuousOn hmem
        exact hne r ⟨by linarith [hr.1, hq₂.1], by linarith [hr.2, hq₁.2]⟩ hfr
    obtain ⟨w₁, hw₁mem, hw₁⟩ := hsurj 1 (by norm_num)
    have hw₁pos : 0 < w₁ := by
      rcases lt_or_eq_of_le hw₁mem.1 with h | h
      · exact h
      · exfalso
        rw [← h, intervalIntegral.integral_same] at hw₁
        norm_num at hw₁
    have hInt1 : IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
        volume 0 w₁ :=
      hInt_of_ne w₁ hw₁mem.1 (by simp only [hΦ_def]; rw [hw₁]; norm_num)
    rcases hdich with hpos | hneg
    · exfalso
      have hnonneg : 0 ≤ ∫ q in 0..w₁, (Mechanism.psi T (Real.toNNReal q))⁻¹ := by
        rw [intervalIntegral.integral_of_le hw₁mem.1]
        apply integral_nonneg_of_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
        exact inv_nonneg.mpr (hpos q ⟨hq.1, by linarith [hq.2, hw₁mem.2]⟩).le
      rw [hw₁] at hnonneg
      norm_num at hnonneg
    · exact hneg
  -- The integral of 1/f over a positive subinterval is strictly negative
  -- (1/f is continuous and negative there, so it attains a negative max).
  have hInt_neg : ∀ u₁ u₂ : ℝ, 0 < u₁ → u₁ < u₂ → u₂ < b →
      (∫ q in u₁..u₂, (Mechanism.psi T (Real.toNNReal q))⁻¹) < 0 := by
    intro u₁ u₂ hu₁ hu₁₂ hu₂
    have hcontI : ContinuousOn (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
        (Icc u₁ u₂) :=
      (hB3.1 u₁ u₂ hu₁ hu₁₂.le (fun q hq => hne q ⟨lt_of_lt_of_le hu₁ hq.1, by linarith [hq.2, hu₂]⟩)).1
    obtain ⟨x₀, hx₀, hmax⟩ := IsCompact.exists_isMaxOn isCompact_Icc
      ⟨u₁, le_refl _, hu₁₂.le⟩ hcontI
    have hmax' : ∀ y ∈ Icc u₁ u₂,
        (Mechanism.psi T (Real.toNNReal y))⁻¹ ≤ (Mechanism.psi T (Real.toNNReal x₀))⁻¹ :=
      Filter.eventually_principal.mp hmax
    have hM : (Mechanism.psi T (Real.toNNReal x₀))⁻¹ < 0 :=
      inv_lt_zero'.mpr (hsign x₀ ⟨lt_of_lt_of_le hu₁ hx₀.1, by linarith [hx₀.2, hu₂]⟩)
    have hInt12 : IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
        volume u₁ u₂ := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hu₁₂.le]
      exact hcontI
    have hle : (∫ q in u₁..u₂, (Mechanism.psi T (Real.toNNReal q))⁻¹)
        ≤ ∫ q in u₁..u₂, (Mechanism.psi T (Real.toNNReal x₀))⁻¹ := by
      apply intervalIntegral.integral_mono_on hu₁₂.le hInt12 intervalIntegrable_const
      intro q hq
      exact hmax' q ⟨hq.1, hq.2⟩
    have hconst : (∫ q in u₁..u₂, (Mechanism.psi T (Real.toNNReal x₀))⁻¹)
        = (u₂ - u₁) * (Mechanism.psi T (Real.toNNReal x₀))⁻¹ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst] at hle
    exact lt_of_le_of_lt hle (mul_neg_of_pos_of_neg (by linarith) hM)
  -- The time map strictly decreases when its left end is integrable.
  have hΦlt : ∀ u₁ u₂ : ℝ, 0 < u₁ → u₁ < u₂ → u₂ < b →
      IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹) volume 0 u₁ →
      Φ₀ u₂ < Φ₀ u₁ := by
    intro u₁ u₂ hu₁ hu₁₂ hu₂ hInt
    have hInt12 : IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
        volume u₁ u₂ := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hu₁₂.le]
      exact (hB3.1 u₁ u₂ hu₁ hu₁₂.le (fun q hq => hne q ⟨lt_of_lt_of_le hu₁ hq.1, by linarith [hq.2, hu₂]⟩)).1
    have hadd := intervalIntegral.integral_add_adjacent_intervals hInt hInt12
    have hneg := hInt_neg u₁ u₂ hu₁ hu₁₂ hu₂
    simp only [hΦ_def]
    linarith [hadd, hneg]
  -- Two-step comparison: the decrease from u₂ to u₃, with integrability only
  -- at the left anchor u₁.
  have hΦlt2 : ∀ u₁ u₂ u₃ : ℝ, 0 < u₁ → u₁ < u₂ → u₂ < u₃ → u₃ < b →
      IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹) volume 0 u₁ →
      Φ₀ u₃ < Φ₀ u₂ := by
    intro u₁ u₂ u₃ hu₁ hu₁₂ hu₂₃ hu₃ hInt
    have hcontI : ∀ (a' b' : ℝ), 0 < a' → a' < b' → b' < b →
        ContinuousOn (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹) (Icc a' b') := by
      intro a' b' ha' hab' hb'
      exact (hB3.1 a' b' ha' hab'.le
        (fun q hq => hne q ⟨lt_of_lt_of_le ha' hq.1, by linarith [hq.2, hb']⟩)).1
    have hInt12 : IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
        volume u₁ u₂ := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hu₁₂.le]
      exact hcontI u₁ u₂ hu₁ hu₁₂ (by linarith [hu₂₃, hu₃])
    have hInt13 : IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
        volume u₁ u₃ := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by linarith [hu₁, hu₁₂, hu₂₃] : u₁ ≤ u₃)]
      exact hcontI u₁ u₃ hu₁ (by linarith [hu₁₂, hu₂₃]) hu₃
    have hInt23 : IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
        volume u₂ u₃ := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hu₂₃.le]
      exact hcontI u₂ u₃ (by linarith [hu₁, hu₁₂]) hu₂₃ hu₃
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals hInt hInt13
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals hInt hInt12
    have hadd3 := intervalIntegral.integral_add_adjacent_intervals hInt12 hInt23
    have hneg := hInt_neg u₂ u₃ (by linarith [hu₁, hu₁₂]) hu₂₃ hu₃
    simp only [hΦ_def]
    linarith [hadd1, hadd2, hadd3, hneg]
  -- Anchor shift at a positive left end, given integrability from 0.
  have hanchor0 : ∀ (a' b' w : ℝ), 0 < a' → a' ≤ b' → b' < b →
      IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹) volume 0 a' →
      (∀ q ∈ Icc a' b', Mechanism.psi T (Real.toNNReal q) ≠ 0) →
      w ∈ Icc a' b' →
      Φ₀ w = (∫ q in a'..w, (Mechanism.psi T (Real.toNNReal q))⁻¹)
        - ∫ q in a'..0, (Mechanism.psi T (Real.toNNReal q))⁻¹ := by
    intro a' b' w ha'pos ha'b' hb'b hInt0 hne' hw
    have hB3a := hB3.1 a' b' ha'pos ha'b' hne'
    have hInt2 : IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
        volume a' w := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (show a' ≤ w by linarith [hw.1])]
      exact hB3a.1.mono (Icc_subset_Icc le_rfl hw.2)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hInt0 hInt2
    simp only [hΦ_def]
    rw [← hadd, intervalIntegral.integral_symm]
    ring
  -- The time map has derivative 1/f at w, given integrability from 0 to a
  -- positive anchor below w.
  have hΦderiv_at : ∀ (a' w : ℝ), 0 < a' → a' < w → w < b →
      IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹) volume 0 a' →
      HasDerivAt Φ₀ (Mechanism.psi T (Real.toNNReal w))⁻¹ w := by
    intro a' w ha' haw hwb hInt0
    set b' := (w + b) / 2 with hb'_def
    have hb' : w < b' ∧ b' < b := ⟨by linarith, by linarith⟩
    have hne' : ∀ q ∈ Icc a' b', Mechanism.psi T (Real.toNNReal q) ≠ 0 := by
      intro q hq
      exact hne q ⟨by linarith [hq.1, ha'], by linarith [hq.2, hb'.2]⟩
    have hB3a := hB3.1 a' b' ha' (by linarith [haw, hb'.1]) hne'
    have hderiv_a : HasDerivAt
        (fun u => ∫ q in a'..u, (Mechanism.psi T (Real.toNNReal q))⁻¹)
        (Mechanism.psi T (Real.toNNReal w))⁻¹ w :=
      hB3a.2.1 w ⟨by linarith [haw], by linarith [hb'.1]⟩
    have hEq : (fun u => (∫ q in a'..u, (Mechanism.psi T (Real.toNNReal q))⁻¹)
          - ∫ q in a'..0, (Mechanism.psi T (Real.toNNReal q))⁻¹)
        =ᶠ[𝓝 w] Φ₀ := by
      filter_upwards [Ioo_mem_nhds haw hb'.1] with u hu
      exact (hanchor0 a' b' u ha' (by linarith [haw, hb'.1]) hb'.2 hInt0 hne'
        ⟨hu.1.le, hu.2.le⟩).symm
    have h2 := hderiv_a.sub_const (∫ q in a'..0, (Mechanism.psi T (Real.toNNReal q))⁻¹)
    exact h2.congr_of_eventuallyEq hEq.symm
  -- The inverse branch, with v 0 = 0 pinned explicitly.
  obtain ⟨v, hvΦ, hvMem, hv0⟩ :
      ∃ v : ℝ → ℝ, (∀ t, 0 < t → Φ₀ (v t) = -t) ∧ (∀ t, 0 ≤ t → v t ∈ Ico 0 b) ∧
        v 0 = 0 := by
    refine ⟨fun t => if h : 0 < t then Classical.choose (hsurj t h.le) else 0, ?_, ?_, ?_⟩
    · intro t ht
      simp only [dif_pos ht]
      exact (Classical.choose_spec (hsurj t ht.le)).2
    · intro t ht
      rcases lt_or_eq_of_le ht with ht' | ht'
      · simp only [dif_pos ht']
        exact (Classical.choose_spec (hsurj t ht'.le)).1
      · subst ht'
        simp only [dif_neg (lt_irrefl (0 : ℝ))]
        exact ⟨le_refl 0, hb⟩
    · simp only [dif_neg (lt_irrefl (0 : ℝ))]
  have hvΦ' : ∀ t, 0 ≤ t → Φ₀ (v t) = -t := by
    intro t ht
    rcases lt_or_eq_of_le ht with ht' | ht'
    · exact hvΦ t ht'
    · subst ht'
      rw [hv0, hΦ0]
      norm_num
  have hvt_pos : ∀ t, 0 < t → 0 < v t := by
    intro t ht
    have hmem := hvMem t ht.le
    rcases lt_or_eq_of_le hmem.1 with h | h
    · exact h
    · exfalso
      have h1 := hvΦ t ht
      rw [← h, hΦ0] at h1
      exact (neg_ne_zero.mpr ht.ne') h1.symm
  have hInt_vt : ∀ t, 0 < t →
      IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹) volume 0 (v t) := by
    intro t ht
    exact hInt_of_ne (v t) (hvMem t ht.le).1
      (by rw [hvΦ t ht]; exact neg_ne_zero.mpr ht.ne')
  -- Continuity of the inverse branch within Ici 0.
  have hv_cont : ∀ t, 0 ≤ t → Tendsto v (𝓝[Ici 0] t) (𝓝 (v t)) := by
    intro t ht
    rcases lt_or_eq_of_le ht with ht' | ht'
    · -- t > 0: two-sided bound via the strict decrease of Φ₀.
      have hInt := hInt_vt t ht'
      rw [tendsto_order]
      constructor
      · intro y hy
        have hvt := hvMem t ht'.le
        have hvtpos := hvt_pos t ht'
        set w1 := (max y 0 + v t) / 2 with hw1_def
        have hw1lt : w1 < v t := by
          have h1 : max y 0 < v t := max_lt_iff.mpr ⟨hy, hvtpos⟩
          linarith
        have hw1gt : y < w1 := by
          have h1 : y ≤ max y 0 := le_max_left _ _
          linarith
        have hw1pos : 0 < w1 := by
          have h1 : (0 : ℝ) ≤ max y 0 := le_max_right _ _
          linarith [hvtpos]
        have hw1b : w1 < b := lt_trans hw1lt hvt.2
        have hΦw1 : -t < Φ₀ w1 := by
          have h := hΦlt w1 (v t) hw1pos hw1lt hvt.2
            (hInt.mono_set (by
              rw [Set.uIcc_of_le hw1pos.le, Set.uIcc_of_le hvt.1]
              exact Icc_subset_Icc le_rfl hw1lt.le))
          rw [hvΦ t ht'] at h
          exact h
        have hU : Ioi (-(Φ₀ w1)) ∈ 𝓝[Ici 0] t :=
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith [hΦw1]))
        have hU2 : Ioi (t / 2) ∈ 𝓝[Ici 0] t :=
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith [ht']))
        filter_upwards [hU, hU2, self_mem_nhdsWithin] with s hsU hsU2 hs0
        have hsU' : -(Φ₀ w1) < s := hsU
        have hsU2' : t / 2 < s := hsU2
        have hs0' : 0 ≤ s := hs0
        have hspos : 0 < s := by linarith [hsU2', ht']
        have hvs : 0 < v s := hvt_pos s hspos
        have hΦvs : Φ₀ (v s) = -s := hvΦ s hspos
        rcases lt_trichotomy (v s) w1 with h | h | h
        · have hIntvs : IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
              volume 0 (v s) :=
            hInt_of_ne (v s) (hvMem s hspos.le).1
              (by rw [hΦvs]; exact neg_ne_zero.mpr hspos.ne')
          have hlt : Φ₀ w1 < Φ₀ (v s) := hΦlt (v s) w1 hvs h hw1b hIntvs
          rw [hΦvs] at hlt
          linarith [hlt, hsU']
        · rw [h]
          exact hw1gt
        · exact lt_trans hw1gt h
      · intro y hy
        have hvt := hvMem t ht'.le
        have hvtpos := hvt_pos t ht'
        set w2 := (v t + min y b) / 2 with hw2_def
        have hw2lt : v t < w2 := by
          have h1 : v t < min y b := lt_min_iff.mpr ⟨hy, hvt.2⟩
          linarith
        have hw2gt : w2 < y := by
          have h1 : min y b ≤ y := min_le_left _ _
          linarith
        have hw2b : w2 < b := by
          have h1 : min y b ≤ b := min_le_right _ _
          linarith
        have hΦw2 : Φ₀ w2 < -t := by
          have h := hΦlt (v t) w2 hvtpos hw2lt hw2b hInt
          rw [hvΦ t ht'] at h
          exact h
        have hU : Iio (-(Φ₀ w2)) ∈ 𝓝[Ici 0] t :=
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith [hΦw2]))
        have hU2 : Ioi (t / 2) ∈ 𝓝[Ici 0] t :=
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith [ht']))
        filter_upwards [hU, hU2, self_mem_nhdsWithin] with s hsU hsU2 hs0
        have hsU' : s < -(Φ₀ w2) := hsU
        have hsU2' : t / 2 < s := hsU2
        have hs0' : 0 ≤ s := hs0
        have hspos : 0 < s := by linarith [hsU2', ht']
        have hvs : 0 < v s := hvt_pos s hspos
        have hΦvs : Φ₀ (v s) = -s := hvΦ s hspos
        rcases lt_trichotomy (v s) w2 with h | h | h
        · exact lt_trans h hw2gt
        · rw [h] at hΦvs
          linarith [hΦvs, hsU']
        · have hlt : Φ₀ (v s) < Φ₀ w2 :=
            hΦlt2 (v t) w2 (v s) hvtpos hw2lt h (hvMem s hspos.le).2 hInt
          rw [hΦvs] at hlt
          linarith [hlt, hsU']
    · -- t = 0: below is trivial (v ≥ 0); above uses w* = min y w₁.
      subst ht'
      rw [hv0]
      rw [tendsto_order]
      constructor
      · intro y hy
        filter_upwards [self_mem_nhdsWithin] with s hs0
        exact lt_of_lt_of_le hy (hvMem s hs0).1
      · intro y hy
        obtain ⟨w₁, hw₁mem, hw₁⟩ := hsurj 1 (by norm_num)
        have hw₁pos : 0 < w₁ := by
          rcases lt_or_eq_of_le hw₁mem.1 with h | h
          · exact h
          · exfalso
            rw [← h, intervalIntegral.integral_same] at hw₁
            norm_num at hw₁
        set wstar := min y w₁ with hwstar_def
        have hwstar_pos : 0 < wstar := lt_min hy hw₁pos
        have hwstar_y : wstar ≤ y := min_le_left _ _
        have hwstar_w1 : wstar ≤ w₁ := min_le_right _ _
        by_cases hInt : IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
            volume 0 wstar
        · -- Φ₀(w*) < 0, so s < -Φ₀(w*) forces v s < w*.
          have hΦwstar : Φ₀ wstar < 0 := by
            have hInt_half : IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
                volume 0 (wstar / 2) :=
              hInt.mono_set (by
                rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ wstar / 2),
                  Set.uIcc_of_le hwstar_pos.le]
                exact Icc_subset_Icc le_rfl (by linarith))
            have hInt2 : IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
                volume (wstar / 2) wstar := by
              apply ContinuousOn.intervalIntegrable
              rw [Set.uIcc_of_le (by linarith : wstar / 2 ≤ wstar)]
              exact (hB3.1 (wstar / 2) wstar (by linarith) (by linarith)
                (fun q hq => hne q ⟨lt_of_lt_of_le (by linarith [hwstar_pos]) hq.1, by linarith [hq.2, hwstar_w1, hw₁mem.2]⟩)).1
            have hadd := intervalIntegral.integral_add_adjacent_intervals hInt_half hInt2
            have hnonpos : (∫ q in 0..wstar / 2, (Mechanism.psi T (Real.toNNReal q))⁻¹) ≤ 0 := by
              rw [← neg_nonneg, ← intervalIntegral.integral_neg]
              apply intervalIntegral.integral_nonneg (by linarith : (0 : ℝ) ≤ wstar / 2)
              intro q hq
              rcases eq_or_lt_of_le hq.1 with hq0 | hq0
              · subst hq0
                rw [hf0]
                exact neg_nonneg.mpr (inv_nonpos.mpr (neg_nonpos.mpr T.killing.2))
              · exact neg_nonneg.mpr (inv_nonpos.mpr
                  (hsign q ⟨hq0, by linarith [hq.2, hwstar_w1, hw₁mem.2]⟩).le)
            have hneg := hInt_neg (wstar / 2) wstar (by linarith) (by linarith)
              (by linarith [hwstar_w1, hw₁mem.2])
            simp only [hΦ_def]
            linarith [hadd, hnonpos, hneg]
          have hU : Iio (-(Φ₀ wstar)) ∈ 𝓝[Ici 0] (0 : ℝ) :=
            mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith [hΦwstar]))
          filter_upwards [hU, self_mem_nhdsWithin] with s hsU hs0
          have hsU' : s < -(Φ₀ wstar) := hsU
          have hs0' : 0 ≤ s := hs0
          have hlt : v s < wstar := by
            by_contra hcon
            push Not at hcon
            have hspos : 0 < s := by
              rcases lt_or_eq_of_le hs0' with h' | h'
              · exact h'
              · exfalso
                subst h'
                rw [hv0] at hcon
                linarith [hwstar_pos]
            rcases lt_or_eq_of_le hcon with h | h
            · have hlt2 : Φ₀ (v s) < Φ₀ wstar :=
                hΦlt wstar (v s) hwstar_pos h (hvMem s hs0').2 hInt
              rw [hvΦ s hspos] at hlt2
              linarith [hlt2, hsU']
            · have hΦvs : Φ₀ (v s) = -s := hvΦ s hspos
              rw [← h] at hΦvs
              linarith [hΦvs, hsU']
          exact lt_of_lt_of_le hlt hwstar_y
        · -- Not integrable on [0, w*]: v s < w* for every s ≥ 0.
          filter_upwards [self_mem_nhdsWithin] with s hs0
          have hs0' : 0 ≤ s := hs0
          have hlt : v s < wstar := by
            by_contra hcon
            push Not at hcon
            rcases lt_or_eq_of_le hs0' with hspos | hspos
            · have hIntvs : IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
                  volume 0 (v s) :=
                hInt_of_ne (v s) (hvMem s hs0').1
                  (by rw [hvΦ s hspos]; exact neg_ne_zero.mpr hspos.ne')
              exact hInt (hIntvs.mono_set (by
                rw [Set.uIcc_of_le hwstar_pos.le, Set.uIcc_of_le (hvMem s hs0').1]
                exact Icc_subset_Icc le_rfl hcon))
            · subst hspos
              rw [hv0] at hcon
              linarith [hwstar_pos]
          exact lt_of_lt_of_le hlt hwstar_y
  -- The ODE.
  have hderiv : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => v s)
      (-(Mechanism.psi T (Real.toNNReal (v t)))) (Ici 0) t := by
    intro t ht
    rcases lt_or_eq_of_le ht with ht' | ht'
    · -- t > 0: slope argument as in B4a, anchored at v t / 2.
      rw [hasDerivWithinAt_iff_tendsto_slope]
      have hvt := hvMem t ht'.le
      have hvtpos := hvt_pos t ht'
      have hInt := hInt_vt t ht'
      have hΦt : HasDerivAt Φ₀ (Mechanism.psi T (Real.toNNReal (v t)))⁻¹ (v t) :=
        hΦderiv_at (v t / 2) (v t) (by linarith) (by linarith) hvt.2
          (hInt.mono_set (by
            rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ v t / 2), Set.uIcc_of_le hvt.1]
            exact Icc_subset_Icc le_rfl (by linarith)))
      have hslopeΦ : Tendsto (slope Φ₀ (v t)) (𝓝[≠] (v t))
          (𝓝 (Mechanism.psi T (Real.toNNReal (v t)))⁻¹) :=
        hΦt.tendsto_slope
      have hle1 : 𝓝[Ici (0 : ℝ) \ {t}] t ≤ 𝓝[Ici (0 : ℝ)] t :=
        nhdsWithin_mono t Set.sdiff_subset
      have hle2 : 𝓝[Ici (0 : ℝ) \ {t}] t ≤ 𝓝[≠] t :=
        nhdsWithin_mono t (fun x hx => hx.2)
      have hL : Tendsto v (𝓝[Ici (0 : ℝ) \ {t}] t) (𝓝 (v t)) :=
        (hv_cont t ht'.le).mono_left hle1
      have hne_ev : ∀ᶠ s in (𝓝[Ici (0 : ℝ) \ {t}] t), s ≠ t := by
        have h1 : ∀ᶠ s in 𝓝[≠] t, s ≠ t := self_mem_nhdsWithin
        exact h1.filter_mono hle2
      have h0_ev : ∀ᶠ s in (𝓝[Ici (0 : ℝ) \ {t}] t), s ∈ Ici (0 : ℝ) := by
        have h1 : ∀ᶠ s in 𝓝[Ici 0] t, s ∈ Ici (0 : ℝ) := self_mem_nhdsWithin
        exact h1.filter_mono hle1
      have hLne : Tendsto v (𝓝[Ici (0 : ℝ) \ {t}] t) (𝓝[≠] (v t)) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within v hL
        filter_upwards [hne_ev, h0_ev] with s hsne hs0
        rw [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro hEq
        have h1 := hvΦ' s hs0
        have h2 := hvΦ' t ht'.le
        rw [hEq] at h1
        exact hsne (by linarith [h1, h2])
      have hcomp : Tendsto (fun s => slope Φ₀ (v t) (v s)) (𝓝[Ici (0 : ℝ) \ {t}] t)
          (𝓝 (Mechanism.psi T (Real.toNNReal (v t)))⁻¹) :=
        hslopeΦ.comp hLne
      have hfv : Mechanism.psi T (Real.toNNReal (v t)) ≠ 0 := hne (v t) ⟨hvtpos, hvt.2⟩
      have hinv : Tendsto (fun s => (slope Φ₀ (v t) (v s))⁻¹) (𝓝[Ici (0 : ℝ) \ {t}] t)
          (𝓝 (Mechanism.psi T (Real.toNNReal (v t)))) := by
        simpa using hcomp.inv₀ (inv_ne_zero hfv)
      have hneg : Tendsto (fun s => -(slope Φ₀ (v t) (v s))⁻¹) (𝓝[Ici (0 : ℝ) \ {t}] t)
          (𝓝 (-(Mechanism.psi T (Real.toNNReal (v t))))) := by
        simpa using hinv.neg
      apply hneg.congr'
      filter_upwards [hne_ev, h0_ev] with s hsne hs0
      have hvs : v s ≠ v t := by
        intro hEq
        have h1 := hvΦ' s hs0
        have h2 := hvΦ' t ht'.le
        rw [hEq] at h1
        exact hsne (by linarith [h1, h2])
      have hΦs : Φ₀ (v s) = -s := hvΦ' s hs0
      have hΦt' : Φ₀ (v t) = -t := hvΦ' t ht'.le
      show -(slope Φ₀ (v t) (v s))⁻¹ = slope v t s
      simp only [slope, smul_eq_mul, vsub_eq_sub]
      rw [hΦs, hΦt']
      have h1 : v s - v t ≠ 0 := sub_ne_zero.mpr hvs
      have h2 : s - t ≠ 0 := sub_ne_zero.mpr hsne
      have h3 : t - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hsne)
      have h4 : -s + t ≠ 0 := by
        have e : -s + t = t - s := by ring
        rw [e]
        exact h3
      field_simp
      rw [show -s - -t = -(s - t) by ring, div_neg, div_self h2, neg_neg]
    · -- t = 0.
      subst ht'
      rw [hv0, hasDerivWithinAt_iff_tendsto_slope]
      by_cases hf0ne : Mechanism.psi T (Real.toNNReal 0) ≠ 0
      · -- f(0) ≠ 0: Φ₀ has derivative 1/f(0) at 0 (FTC on ∫₋₁^·).
        have h1 : ∀ᶠ q in 𝓝 (0 : ℝ), Mechanism.psi T (Real.toNNReal q) ≠ 0 := by
          exact (hcont.tendsto 0).eventually (isOpen_ne.mem_nhds hf0ne)
        obtain ⟨δ₁, hδ₁, hδ₁'⟩ : ∃ δ₁ : ℝ, 0 < δ₁ ∧
            ∀ q ∈ Ioo (-δ₁) δ₁, Mechanism.psi T (Real.toNNReal q) ≠ 0 := by
          obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp h1
          exact ⟨ε, hε, fun q hq => hball (by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero]
            exact abs_lt.mpr ⟨hq.1, hq.2⟩)⟩
        set δ := min (δ₁ / 2) b with hδ_def
        have hδpos : 0 < δ := lt_min (by linarith [hδ₁]) hb
        have hδne : ∀ q ∈ Icc (-1) δ, Mechanism.psi T (Real.toNNReal q) ≠ 0 := by
          intro q hq
          rcases lt_or_ge q 0 with hq0 | hq0
          · rw [show Real.toNNReal q = Real.toNNReal 0 by
              rw [Real.toNNReal_of_nonpos hq0.le, Real.toNNReal_zero]]
            exact hf0ne
          · exact hδ₁' q ⟨by linarith [hq0, hδ₁],
              by linarith [hq.2, min_le_left (δ₁ / 2) b]⟩
        have hcont_g : ContinuousOn (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
            (Icc (-1) δ) :=
          (hcont.continuousOn).inv₀ hδne
        have hInt_neg1_0 : IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
            volume (-1) 0 := by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
          exact hcont_g.mono (Icc_subset_Icc le_rfl hδpos.le)
        have h0mem : (0 : ℝ) ∈ Icc (-1) δ := ⟨by norm_num, hδpos.le⟩
        have hFTC : HasDerivAt (fun u => ∫ q in (-1)..u, (Mechanism.psi T (Real.toNNReal q))⁻¹)
            (Mechanism.psi T (Real.toNNReal 0))⁻¹ 0 :=
          intervalIntegral.integral_hasDerivAt_right hInt_neg1_0
            (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
              (hcont_g.mono Ioo_subset_Icc_self) 0 ⟨by norm_num, hδpos⟩)
            (hcont_g.continuousAt (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) hδpos))
        have hΦ0deriv : HasDerivAt Φ₀ (Mechanism.psi T (Real.toNNReal 0))⁻¹ 0 := by
          have h2 := hFTC.sub_const (∫ q in (-1)..0, (Mechanism.psi T (Real.toNNReal q))⁻¹)
          apply h2.congr_of_eventuallyEq
          filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) hδpos] with u hu
          show Φ₀ u = (∫ q in (-1)..u, (Mechanism.psi T (Real.toNNReal q))⁻¹)
            - ∫ q in (-1)..0, (Mechanism.psi T (Real.toNNReal q))⁻¹
          have hInt0u : IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
              volume 0 u :=
            (hcont_g.mono (Set.uIcc_subset_Icc ⟨by norm_num, hδpos.le⟩ ⟨hu.1.le, hu.2.le⟩)).intervalIntegrable
          have hadd := intervalIntegral.integral_add_adjacent_intervals hInt_neg1_0 hInt0u
          simp only [hΦ_def]
          rw [← hadd]
          ring
        have hslope0 : Tendsto (slope Φ₀ 0) (𝓝[Ici (0 : ℝ) \ {0}] 0)
            (𝓝 (Mechanism.psi T (Real.toNNReal 0))⁻¹) := by
          have h : HasDerivWithinAt Φ₀ (Mechanism.psi T (Real.toNNReal 0))⁻¹ (Ici 0) 0 :=
            hΦ0deriv.hasDerivWithinAt
          exact hasDerivWithinAt_iff_tendsto_slope.mp h
        have hLne : Tendsto v (𝓝[Ici (0 : ℝ) \ {0}] 0) (𝓝[Ici (0 : ℝ) \ {0}] 0) := by
          have hL0 : Tendsto v (𝓝[Ici (0 : ℝ) \ {0}] 0) (𝓝[Ici (0 : ℝ) \ {0}] (v 0)) := by
            apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within v
              ((hv_cont 0 le_rfl).mono_left (nhdsWithin_mono 0 Set.sdiff_subset))
            filter_upwards [self_mem_nhdsWithin] with s hs
            have hsne' : s ≠ 0 := fun h => hs.2 (Set.mem_singleton_iff.mpr h)
            have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hsne')
            exact ⟨(hvMem s hspos.le).1, by
              rw [Set.mem_singleton_iff]
              exact ne_of_gt (hvt_pos s hspos)⟩
          rwa [hv0] at hL0
        have hcomp : Tendsto (fun s => slope Φ₀ 0 (v s)) (𝓝[Ici (0 : ℝ) \ {0}] 0)
            (𝓝 (Mechanism.psi T (Real.toNNReal 0))⁻¹) :=
          hslope0.comp hLne
        have hinv : Tendsto (fun s => (slope Φ₀ 0 (v s))⁻¹) (𝓝[Ici (0 : ℝ) \ {0}] 0)
            (𝓝 (Mechanism.psi T (Real.toNNReal 0))) := by
          simpa using hcomp.inv₀ (inv_ne_zero hf0ne)
        have hneg : Tendsto (fun s => -(slope Φ₀ 0 (v s))⁻¹) (𝓝[Ici (0 : ℝ) \ {0}] 0)
            (𝓝 (-(Mechanism.psi T (Real.toNNReal 0)))) := by
          simpa using hinv.neg
        apply hneg.congr'
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hsne' : s ≠ 0 := fun h => hs.2 (Set.mem_singleton_iff.mpr h)
        have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hsne')
        have hvs : v s ≠ 0 := ne_of_gt (hvt_pos s hspos)
        have hΦs : Φ₀ (v s) = -s := hvΦ s hspos
        show -(slope Φ₀ 0 (v s))⁻¹ = slope v 0 s
        simp only [slope, smul_eq_mul, vsub_eq_sub, hv0, hΦ0, hΦs, sub_zero]
        rw [mul_inv, inv_neg, inv_inv, mul_neg, neg_neg, mul_comm]
      · -- f(0) = 0: the derivative value is 0; squeeze v s / s → 0.
        have hf0zero : Mechanism.psi T (Real.toNNReal 0) = 0 := by
          by_contra hne'
          exact hf0ne hne'
        have hfinv : Tendsto (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹) (𝓝[>] 0)
            atBot := by
          have h1 : Tendsto (fun q => Mechanism.psi T (Real.toNNReal q)) (𝓝[>] 0)
              (𝓝 (Mechanism.psi T (Real.toNNReal 0))) := by
            exact (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
          have h2 : ∀ᶠ q in 𝓝[>] (0 : ℝ), Mechanism.psi T (Real.toNNReal q) ∈ Iio 0 := by
            filter_upwards [Ioo_mem_nhdsGT hb] with q hq
            exact hsign q hq
          have h3 := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 h2
          rw [hf0zero] at h3
          exact h3.inv_tendsto_nhdsLT_zero
        have hbound : ∀ M : ℝ, M < 0 → ∀ᶠ s in 𝓝[Ici (0 : ℝ) \ {0}] 0, v s / s ≤ -1 / M := by
          intro M hM
          have hMne : M ≠ 0 := ne_of_lt hM
          have hMev : ∀ᶠ q in 𝓝[>] (0 : ℝ), (Mechanism.psi T (Real.toNNReal q))⁻¹ < M :=
            hfinv.eventually (Iio_mem_atBot M)
          obtain ⟨δ, hδpos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧
              ∀ q ∈ Ioo 0 δ, (Mechanism.psi T (Real.toNNReal q))⁻¹ < M := by
            obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hMev
            exact ⟨ε, hε, fun q hq => hball ⟨by
              rw [Metric.mem_ball, Real.dist_eq, sub_zero]
              exact abs_lt.mpr ⟨by linarith [hq.1, hε], hq.2⟩, hq.1⟩⟩
          have hvs_ev : ∀ᶠ s in 𝓝[Ici (0 : ℝ) \ {0}] 0, v s < δ := by
            have h1 : ∀ᶠ s in 𝓝[Ici 0] 0, v s < δ :=
              (hv_cont 0 le_rfl).eventually (Iio_mem_nhds (by rw [hv0]; exact hδpos))
            exact h1.filter_mono (nhdsWithin_mono 0 Set.sdiff_subset)
          filter_upwards [hvs_ev, self_mem_nhdsWithin] with s hsδ hs
          have hsne' : s ≠ 0 := fun h => hs.2 (Set.mem_singleton_iff.mpr h)
          have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hsne')
          have hvs : 0 < v s := hvt_pos s hspos
          have hΦvs : Φ₀ (v s) = -s := hvΦ s hspos
          have hIntvs : IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
              volume 0 (v s) :=
            hInt_of_ne (v s) (hvMem s hspos.le).1
              (by rw [hΦvs]; exact neg_ne_zero.mpr hspos.ne')
          have hmono : Φ₀ (v s) ≤ (v s - 0) * M := by
            have h : (∫ q in 0..v s, (Mechanism.psi T (Real.toNNReal q))⁻¹)
                ≤ ∫ q in 0..v s, (M : ℝ) := by
              apply intervalIntegral.integral_mono_on_of_le_Ioo (hvMem s hspos.le).1 hIntvs
                intervalIntegrable_const
              intro q hq
              exact (hδ q ⟨hq.1, lt_trans hq.2 hsδ⟩).le
            rw [intervalIntegral.integral_const, smul_eq_mul] at h
            exact h
          rw [hΦvs] at hmono
          have e1 : (v s - 0) * M = M * v s := by ring
          rw [e1] at hmono
          rw [div_le_iff₀ hspos]
          have e2 : (-1 / M) * s = s / (-M) := by
            rw [div_mul_eq_mul_div, neg_one_mul, neg_div, div_neg]
          rw [e2, le_div_iff₀ (show (0 : ℝ) < -M by linarith [hM])]
          have e4 : v s * (-M) = -(M * v s) := by ring
          rw [e4]
          linarith [hmono]
        rw [hf0zero, neg_zero, Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        have hδ : ∀ᶠ s in 𝓝[Ici (0 : ℝ) \ {0}] 0, v s / s ≤ -1 / (-(2 / ε)) :=
          hbound (-(2 / ε)) (neg_lt_zero.mpr (div_pos (by norm_num) hε))
        have hε2 : -1 / (-(2 / ε)) = ε / 2 := by rw [neg_div_neg_eq, one_div_div]
        rw [hε2] at hδ
        have hδmem : {s : ℝ | v s / s ≤ ε / 2} ∈ 𝓝[Ici (0 : ℝ) \ {0}] 0 := hδ
        obtain ⟨δ', hδ'pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp hδmem
        refine ⟨δ', hδ'pos, ?_⟩
        intro x hx hxδ
        have hle : v x / x ≤ ε / 2 := hball ⟨Metric.mem_ball.mpr hxδ, hx⟩
        have hle' : x⁻¹ * v x ≤ ε / 2 := by
          rw [mul_comm, ← div_eq_mul_inv]
          exact hle
        have hsne' : x ≠ 0 := fun h => hx.2 (Set.mem_singleton_iff.mpr h)
        have hspos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hsne')
        have hslope : slope v 0 x = x⁻¹ * v x := by
          simp only [slope, smul_eq_mul, vsub_eq_sub, hv0, sub_zero]
        rw [hslope, Real.dist_eq, sub_zero,
          abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hspos.le) (hvt_pos x hspos).le)]
        linarith [hle', hε]
  exact ⟨v, hv0, hvMem, hderiv⟩
