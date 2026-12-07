-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.branching_ode_inverse_branch
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T01:12:14.149141+00:00
-- url     : https://prove2.me/submissions/db757751-f067-4074-936d-59a758db79fd

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Theorems.hex_b7.hex_64.Thm_Kyprianou_Ch10_Grey_branching_psi_c1_on_Ioi
import Theorems.hex_dc.hex_85.Thm_Kyprianou_Ch10_Grey_branching_psi_sign_structure
import Theorems.hex_ab.hex_61.Thm_Kyprianou_Ch10_Grey_branching_time_map
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- Step B4a of the keystone cumulant-ODE build: the inverse-function assembly
on one nonvanishing branch.

Let `f(q) = psi T (toNNReal q)` and `Phi(w) = ∫_θ^w dq / f(q)` be the time map
anchored at `θ`, on an interval `(a, b)` with `0 ≤ a < θ < b` on which `f`
never vanishes. If the time map is surjective onto the negative half-line
(`∀ t ≥ 0, ∃ w ∈ (a, b), Phi w = -t` — the content B4b discharges from B3's
endpoint divergences), then the inverse branch `v(t) = Phi⁻¹(-t)` satisfies
`v(0) = θ`, stays in `(a, b)`, and solves the ODE `v'(t) = -f(v(t))` at every
`t ≥ 0` in `HasDerivWithinAt` form within `Ici 0` (including `t = 0`).

The derivative is proved directly from the slope of `Phi` (there is no
inverse-function theorem for `HasDerivAt` in this Mathlib rev): for `s ≠ t`,
`(v s - v t)/(s - t) = -(slope Phi (v t) (v s))⁻¹`, and `slope Phi (v t) → 1/f(v t)`
as `v s → v t`, using continuity of the inverse branch (proved by hand from
strict monotonicity via `tendsto_order`).

The finite-time-arrival sub-case is vacuous on genuine branches: the only
finite endpoint value of `Phi` is `Phi(0+)` when `f < 0` near `0`, and there
`u` moves away from `0`, so `-t` never meets a finite endpoint value; the
`θ = 0` corner (killing `> 0`: departure from `0`; killing `= 0`: the constant
`0` branch) is handled by the assembly step B4b, not here. -/
theorem solution (T : Mechanism.Parameters) :
    ∀ (a θ b : ℝ), 0 ≤ a → a < θ → θ < b →
      (∀ q ∈ Ioo a b, Mechanism.psi T (Real.toNNReal q) ≠ 0) →
      (∀ t : ℝ, 0 ≤ t → ∃ w ∈ Ioo a b,
        (∫ q in θ..w, (Mechanism.psi T (Real.toNNReal q))⁻¹) = -t) →
      ∃ v : ℝ → ℝ, v 0 = θ ∧ (∀ t, 0 ≤ t → v t ∈ Ioo a b) ∧
        (∀ t, 0 ≤ t → HasDerivWithinAt (fun s => v s)
          (-(Mechanism.psi T (Real.toNNReal (v t)))) (Ici 0) t) := by
  intro a θ b ha0 haθ hθb hne hsurj
  have hB3 := Kyprianou.Ch10.Grey.branching_time_map T
  have hθmem : θ ∈ Ioo a b := ⟨haθ, hθb⟩
  -- The time map anchored at θ.
  set Φ : ℝ → ℝ := fun w => ∫ q in θ..w, (Mechanism.psi T (Real.toNNReal q))⁻¹
    with hΦ_def
  -- Compact subinterval straddling two points of (a, b), with positive left end.
  have hsub : ∀ x y : ℝ, x ∈ Ioo a b → y ∈ Ioo a b →
      ∃ a' b' : ℝ, a < a' ∧ 0 < a' ∧ a' < x ∧ a' < y ∧ x < b' ∧ y < b' ∧ b' < b ∧
        a' ≤ b' ∧ (∀ q ∈ Icc a' b', Mechanism.psi T (Real.toNNReal q) ≠ 0) := by
    intro x y hx hy
    have hmin : a < min x y := lt_min hx.1 hy.1
    have hmax : max x y < b := max_lt hx.2 hy.2
    have hminx : min x y ≤ x := min_le_left _ _
    have hminy : min x y ≤ y := min_le_right _ _
    have hmaxx : x ≤ max x y := le_max_left _ _
    have hmaxy : y ≤ max x y := le_max_right _ _
    refine ⟨(a + min x y) / 2, (max x y + b) / 2, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
    intro q hq
    apply hne q
    constructor <;> linarith [hq.1, hq.2]
  -- Anchor shift: on a compact subinterval, Φ is (∫_{a'}^·) minus a constant.
  have hanchor : ∀ (a' b' w : ℝ), 0 < a' → a' ≤ b' →
      (∀ q ∈ Icc a' b', Mechanism.psi T (Real.toNNReal q) ≠ 0) →
      w ∈ Icc a' b' → θ ∈ Icc a' b' →
      Φ w = (∫ q in a'..w, (Mechanism.psi T (Real.toNNReal q))⁻¹)
        - ∫ q in a'..θ, (Mechanism.psi T (Real.toNNReal q))⁻¹ := by
    intro a' b' w ha'pos ha'b' hne' hw hθ
    have hB3a := hB3.1 a' b' ha'pos ha'b' hne'
    have hInt1 : IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
        volume a' θ := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hθ.1]
      exact hB3a.1.mono (Icc_subset_Icc le_rfl hθ.2)
    have hInt2 : IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
        volume θ w := by
      apply ContinuousOn.intervalIntegrable
      exact hB3a.1.mono (fun q hq => by
        rw [Set.mem_uIcc] at hq
        rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨le_trans hθ.1 h1, le_trans h2 hw.2⟩
        · exact ⟨le_trans hw.1 h1, le_trans h2 hθ.2⟩)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2
    simp only [hΦ_def]
    rw [← hadd]
    ring
  -- The time map has derivative 1/f at every interior point of the branch.
  have hΦderiv : ∀ w ∈ Ioo a b,
      HasDerivAt Φ (Mechanism.psi T (Real.toNNReal w))⁻¹ w := by
    intro w hw
    obtain ⟨a', b', haa', ha'pos, ha'w, ha'θ, hwb', hθb', hb'b, ha'b', hne'⟩ :=
      hsub w θ hw hθmem
    have hB3a := hB3.1 a' b' ha'pos ha'b' hne'
    have hderiv_a : HasDerivAt
        (fun u => ∫ q in a'..u, (Mechanism.psi T (Real.toNNReal q))⁻¹)
        (Mechanism.psi T (Real.toNNReal w))⁻¹ w :=
      hB3a.2.1 w ⟨ha'w.le, hwb'.le⟩
    have hEq : (fun u => (∫ q in a'..u, (Mechanism.psi T (Real.toNNReal q))⁻¹)
          - ∫ q in a'..θ, (Mechanism.psi T (Real.toNNReal q))⁻¹)
        =ᶠ[𝓝 w] Φ := by
      filter_upwards [Ioo_mem_nhds ha'w hwb'] with u hu
      exact (hanchor a' b' u ha'pos ha'b' hne' ⟨hu.1.le, hu.2.le⟩
        ⟨ha'θ.le, hθb'.le⟩).symm
    have h2 := hderiv_a.sub_const
      (∫ q in a'..θ, (Mechanism.psi T (Real.toNNReal q))⁻¹)
    exact h2.congr_of_eventuallyEq hEq.symm
  -- The sign of f is constant on the branch (B3's dichotomy).
  have hsign : (∀ w ∈ Ioo a b, 0 < Mechanism.psi T (Real.toNNReal w)) ∨
      (∀ w ∈ Ioo a b, Mechanism.psi T (Real.toNNReal w) < 0) := by
    rcases lt_or_gt_of_ne (hne θ hθmem) with hθneg | hθpos'
    · right
      intro w hw
      obtain ⟨a', b', haa', ha'pos, ha'w, ha'θ, hwb', hθb', hb'b, ha'b', hne'⟩ :=
        hsub w θ hw hθmem
      have hneIoo : ∀ v ∈ Ioo a' b', Mechanism.psi T (Real.toNNReal v) ≠ 0 := by
        intro v hv
        exact hne' v ⟨hv.1.le, hv.2.le⟩
      rcases hB3.2.1 a' b' ha'pos (by linarith : a' < b') hneIoo with hpos | hneg
      · exact absurd (hpos θ ⟨ha'θ, hθb'⟩) (not_lt.mpr hθneg.le)
      · exact hneg w ⟨ha'w, hwb'⟩
    · left
      intro w hw
      obtain ⟨a', b', haa', ha'pos, ha'w, ha'θ, hwb', hθb', hb'b, ha'b', hne'⟩ :=
        hsub w θ hw hθmem
      have hneIoo : ∀ v ∈ Ioo a' b', Mechanism.psi T (Real.toNNReal v) ≠ 0 := by
        intro v hv
        exact hne' v ⟨hv.1.le, hv.2.le⟩
      rcases hB3.2.1 a' b' ha'pos (by linarith : a' < b') hneIoo with hpos | hneg
      · exact hpos w ⟨ha'w, hwb'⟩
      · exact absurd (hneg θ ⟨ha'θ, hθb'⟩) (not_lt.mpr hθpos'.le)
  -- Strict monotonicity of Φ on the branch, from its derivative 1/f.
  have hcontΦ : ContinuousOn Φ (Ioo a b) := by
    intro w hw
    exact (hΦderiv w hw).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn Φ (Ioo a b) ∨ StrictAntiOn Φ (Ioo a b) := by
    rcases hsign with hpos | hneg
    · left
      apply strictMonoOn_of_deriv_pos (convex_Ioo a b) hcontΦ
      intro x hx
      rw [interior_Ioo] at hx
      rw [(hΦderiv x hx).deriv]
      exact inv_pos.mpr (hpos x hx)
    · right
      apply strictAntiOn_of_deriv_neg (convex_Ioo a b) hcontΦ
      intro x hx
      rw [interior_Ioo] at hx
      rw [(hΦderiv x hx).deriv]
      exact inv_lt_zero'.mpr (hneg x hx)
  -- The inverse branch, chosen from the surjectivity hypothesis.
  classical
  obtain ⟨v, hvΦ, hvMem⟩ :
      ∃ v : ℝ → ℝ, (∀ t, 0 ≤ t → Φ (v t) = -t) ∧ (∀ t, 0 ≤ t → v t ∈ Ioo a b) := by
    refine ⟨fun t => if ht : 0 ≤ t then Classical.choose (hsurj t ht) else θ, ?_, ?_⟩
    · intro t ht
      simp only [dif_pos ht]
      exact (Classical.choose_spec (hsurj t ht)).2
    · intro t ht
      simp only [dif_pos ht]
      exact (Classical.choose_spec (hsurj t ht)).1
  have hΦθ : Φ θ = 0 := by
    simp only [hΦ_def]
    exact intervalIntegral.integral_same
  have hv0 : v 0 = θ := by
    have h0 := hvΦ 0 le_rfl
    have hmem0 := hvMem 0 le_rfl
    rcases hmono with hm | hm
    · exact hm.injOn hmem0 hθmem (by simp [h0, hΦθ])
    · exact hm.injOn hmem0 hθmem (by simp [h0, hΦθ])
  -- Continuity of the inverse branch within Ici 0.
  have hv_cont : ∀ t, 0 ≤ t → Tendsto v (𝓝[Ici 0] t) (𝓝 (v t)) := by
    intro t ht
    rw [tendsto_order]
    constructor
    · intro y hy
      have hvt := hvMem t ht
      set w1 := (max y a + v t) / 2 with hw1
      have hmax : max y a < v t := max_lt_iff.mpr ⟨hy, hvt.1⟩
      have hle1 : a ≤ max y a := le_max_right _ _
      have hle2 : y ≤ max y a := le_max_left _ _
      have hw1mem : w1 ∈ Ioo a b := ⟨by linarith [hvt.1], by linarith [hvt.2]⟩
      have hw1lt : w1 < v t := by linarith
      have hyw1 : y < w1 := by
        have h1 : y ≤ max y a := le_max_left _ _
        linarith
      rcases hmono with hm | hm
      · have hΦw1 : Φ w1 < -t := by
          have h := hm hw1mem hvt hw1lt
          rw [hvΦ t ht] at h
          exact h
        have hU : Iio (-(Φ w1)) ∈ 𝓝[Ici 0] t :=
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith [hΦw1, ht]))
        filter_upwards [hU, self_mem_nhdsWithin] with s hsU hs0
        have hΦvs : Φ (v s) = -s := hvΦ s hs0
        have hsU' : s < -(Φ w1) := hsU
        have hlt : Φ w1 < Φ (v s) := by rw [hΦvs]; linarith [hsU']
        exact lt_trans hyw1 (by
          by_contra hcon
          push Not at hcon
          exact absurd (hm.monotoneOn (hvMem s hs0) hw1mem hcon) (not_le.mpr hlt))
      · have hΦw1 : -t < Φ w1 := by
          have h := hm hw1mem hvt hw1lt
          rw [hvΦ t ht] at h
          exact h
        have hU : Ioi (-(Φ w1)) ∈ 𝓝[Ici 0] t :=
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith [hΦw1]))
        filter_upwards [hU, self_mem_nhdsWithin] with s hsU hs0
        have hΦvs : Φ (v s) = -s := hvΦ s hs0
        have hsU' : -(Φ w1) < s := hsU
        have hlt : Φ (v s) < Φ w1 := by rw [hΦvs]; linarith [hsU']
        exact lt_trans hyw1 (by
          by_contra hcon
          push Not at hcon
          exact absurd (hm.antitoneOn (hvMem s hs0) hw1mem hcon) (not_le.mpr hlt))
    · intro y hy
      have hvt := hvMem t ht
      set w2 := (v t + min y b) / 2 with hw2
      have hmin : v t < min y b := lt_min_iff.mpr ⟨hy, hvt.2⟩
      have hge1 : min y b ≤ y := min_le_left _ _
      have hge2 : min y b ≤ b := min_le_right _ _
      have hw2mem : w2 ∈ Ioo a b := ⟨by linarith [hvt.1], by linarith [hvt.2]⟩
      have hw2lt : v t < w2 := by linarith
      have hyw2 : w2 < y := by
        have h1 : min y b ≤ y := min_le_left _ _
        linarith
      rcases hmono with hm | hm
      · have hΦw2 : -t < Φ w2 := by
          have h := hm hvt hw2mem hw2lt
          rw [hvΦ t ht] at h
          exact h
        have hU : Ioi (-(Φ w2)) ∈ 𝓝[Ici 0] t :=
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith [hΦw2]))
        filter_upwards [hU, self_mem_nhdsWithin] with s hsU hs0
        have hΦvs : Φ (v s) = -s := hvΦ s hs0
        have hsU' : -(Φ w2) < s := hsU
        have hlt : Φ (v s) < Φ w2 := by rw [hΦvs]; linarith [hsU']
        exact lt_trans (by
          by_contra hcon
          push Not at hcon
          exact absurd (hm.monotoneOn hw2mem (hvMem s hs0) hcon) (not_le.mpr hlt)) hyw2
      · have hΦw2 : Φ w2 < -t := by
          have h := hm hvt hw2mem hw2lt
          rw [hvΦ t ht] at h
          exact h
        have hU : Iio (-(Φ w2)) ∈ 𝓝[Ici 0] t :=
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith [hΦw2, ht]))
        filter_upwards [hU, self_mem_nhdsWithin] with s hsU hs0
        have hΦvs : Φ (v s) = -s := hvΦ s hs0
        have hsU' : s < -(Φ w2) := hsU
        have hlt : Φ w2 < Φ (v s) := by rw [hΦvs]; linarith [hsU']
        exact lt_trans (by
          by_contra hcon
          push Not at hcon
          exact absurd (hm.antitoneOn hw2mem (hvMem s hs0) hcon) (not_le.mpr hlt)) hyw2
  -- The ODE, via the slope of Φ.
  have hderiv : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => v s)
      (-(Mechanism.psi T (Real.toNNReal (v t)))) (Ici 0) t := by
    intro t ht
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hvt : v t ∈ Ioo a b := hvMem t ht
    have hΦt : HasDerivAt Φ (Mechanism.psi T (Real.toNNReal (v t)))⁻¹ (v t) :=
      hΦderiv (v t) hvt
    have hslopeΦ : Tendsto (slope Φ (v t)) (𝓝[≠] (v t))
        (𝓝 (Mechanism.psi T (Real.toNNReal (v t)))⁻¹) :=
      hΦt.tendsto_slope
    have hle1 : 𝓝[Ici (0 : ℝ) \ {t}] t ≤ 𝓝[Ici (0 : ℝ)] t :=
      nhdsWithin_mono t Set.sdiff_subset
    have hle2 : 𝓝[Ici (0 : ℝ) \ {t}] t ≤ 𝓝[≠] t :=
      nhdsWithin_mono t (fun x hx => hx.2)
    have hL : Tendsto v (𝓝[Ici (0 : ℝ) \ {t}] t) (𝓝 (v t)) :=
      (hv_cont t ht).mono_left hle1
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
      have h1 := hvΦ s hs0
      have h2 := hvΦ t ht
      rw [hEq] at h1
      exact hsne (by linarith [h1, h2])
    have hcomp : Tendsto (fun s => slope Φ (v t) (v s)) (𝓝[Ici (0 : ℝ) \ {t}] t)
        (𝓝 (Mechanism.psi T (Real.toNNReal (v t)))⁻¹) :=
      hslopeΦ.comp hLne
    have hfv : Mechanism.psi T (Real.toNNReal (v t)) ≠ 0 := hne (v t) hvt
    have hinv : Tendsto (fun s => (slope Φ (v t) (v s))⁻¹) (𝓝[Ici (0 : ℝ) \ {t}] t)
        (𝓝 (Mechanism.psi T (Real.toNNReal (v t)))) := by
      simpa using hcomp.inv₀ (inv_ne_zero hfv)
    have hneg : Tendsto (fun s => -(slope Φ (v t) (v s))⁻¹) (𝓝[Ici (0 : ℝ) \ {t}] t)
        (𝓝 (-(Mechanism.psi T (Real.toNNReal (v t))))) := by
      simpa using hinv.neg
    apply hneg.congr'
    filter_upwards [hne_ev, h0_ev] with s hsne hs0
    have hvs : v s ≠ v t := by
      intro hEq
      have h1 := hvΦ s hs0
      have h2 := hvΦ t ht
      rw [hEq] at h1
      exact hsne (by linarith [h1, h2])
    have hΦs : Φ (v s) = -s := hvΦ s hs0
    have hΦt' : Φ (v t) = -t := hvΦ t ht
    show -(slope Φ (v t) (v s))⁻¹ = slope v t s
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
  exact ⟨v, hv0, hvMem, hderiv⟩
