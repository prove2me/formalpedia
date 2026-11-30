-- Prove2me | solution 1 for FiniteEnergyPlane.disk_riemannHilbert_eq_zero_of_zeros
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-28T10:23:25.043575+00:00
-- url     : https://prove2.me/submissions/013d83cc-ced7-4b4c-85f5-a275e7b4a553

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_41.hex_52.Thm_FiniteEnergyPlane_eq_zero_or_eventually_ne_zero_of_norm_dbar_le
import Theorems.hex_68.hex_d5.Thm_FiniteEnergyPlane_disk_riemannHilbert_conj_phase_mul
import Theorems.hex_71.hex_29.Thm_FiniteEnergyPlane_exists_lipschitzOnWith_reflect_of_norm_dbar_le
import Theorems.hex_7a.hex_e9.Thm_FiniteEnergyPlane_exists_hasLoopWind_of_lipschitzOnWith_norm_dbar_le
import Theorems.hex_ec.hex_e2.Thm_FiniteEnergyPlane_hasLoopWind_ccwLoop_annulus_eq_add_sum
import Theorems.hex_a4.hex_5c.Thm_FiniteEnergyPlane_hasLoopWind_ccwLoop_eq_sum
import Theorems.hex_0c.hex_d1.Thm_FiniteEnergyPlane_exists_hasLoopWind_of_norm_dbar_le
import Theorems.hex_72.hex_58.Thm_FiniteEnergyPlane_hasLoopWind_mul
import Theorems.hex_ae.hex_2b.Thm_FiniteEnergyPlane_hasLoopWind_conj
import Theorems.hex_c1.hex_ea.Thm_FiniteEnergyPlane_hasLoopWind_unique
import Theorems.hex_0c.hex_60.Thm_FiniteEnergyPlane_dbar_conj_comp_inv_conj
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Order.Interval.Set.Infinite



/-! Elementary identities for the glue of `disk_riemannHilbert_eq_zero_of_zeros`. -/

namespace FiniteEnergyPlane

open Metric Set Complex
open scoped Real

theorem rhu_norm_ccwLoop (R t : ℝ) (hR : 0 ≤ R) : ‖ccwLoop R t‖ = R := by
  simp only [ccwLoop, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR]
  rw [Complex.norm_exp_ofReal_mul_I, mul_one]

theorem rhu_phase_ccwLoop (φ : ℝ → ℂ) (hper : Function.Periodic φ 1) (R : ℝ) (hR : 0 < R)
    (t : ℝ) : φ (arg (ccwLoop R t) / (2 * π)) = φ t := by
  simp only [ccwLoop]
  rw [arg_real_mul _ hR, arg_exp_mul_I]
  have h := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-π) (2 * π * t)
  set n := toIocDiv Real.two_pi_pos (-π) (2 * π * t)
  have : toIocMod Real.two_pi_pos (-π) (2 * π * t) / (2 * π) = t - n * 1 := by
    have hpi : (2 * π) ≠ 0 := by positivity
    rw [zsmul_eq_mul] at h
    field_simp
    linarith
  rw [this, hper.sub_int_mul_eq]

theorem rhu_inv_conj_eq (z : ℂ) : (starRingEnd ℂ z)⁻¹ = ((normSq z)⁻¹ : ℝ) * z := by
  rw [inv_def, Complex.conj_conj, normSq_conj, mul_comm]

theorem rhu_norm_inv_conj (z : ℂ) : ‖(starRingEnd ℂ z)⁻¹‖ = ‖z‖⁻¹ := by
  rw [norm_inv, Complex.norm_conj]

theorem rhu_inv_conj_inv_conj (z : ℂ) : (starRingEnd ℂ (starRingEnd ℂ z)⁻¹)⁻¹ = z := by
  rw [map_inv₀, Complex.conj_conj, inv_inv]

theorem rhu_inv_conj_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : (starRingEnd ℂ z)⁻¹ = z := by
  rw [rhu_inv_conj_eq, normSq_eq_norm_sq, hz]; simp

theorem rhu_arg_inv_conj (z : ℂ) (hz : z ≠ 0) : arg (starRingEnd ℂ z)⁻¹ = arg z := by
  rw [rhu_inv_conj_eq, arg_real_mul _ (inv_pos.2 (normSq_pos.2 hz))]

theorem rhu_inv_conj_ccwLoop (b t : ℝ) (hb : 0 < b) :
    (starRingEnd ℂ (ccwLoop b t))⁻¹ = ccwLoop b⁻¹ t := by
  have h0 : ccwLoop b t ≠ 0 := by
    intro h; have := rhu_norm_ccwLoop b t hb.le; rw [h, norm_zero] at this; linarith
  rw [rhu_inv_conj_eq, normSq_eq_norm_sq, rhu_norm_ccwLoop b t hb.le]
  simp only [ccwLoop]
  push_cast
  field_simp

end FiniteEnergyPlane

/-! Glue for `disk_riemannHilbert_eq_zero_of_zeros`. -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff NNReal Real

/-- From isolation in a punctured neighbourhood and an open set around `p`, a ball. -/
theorem rhu_exists_ball_of_eventually {f : ℂ → ℂ} {p : ℂ} {V : Set ℂ} (hV : V ∈ 𝓝 p)
    (h : ∀ᶠ y in 𝓝[≠] p, f y ≠ 0) :
    ∃ ε > (0 : ℝ), ball p ε ⊆ V ∧ ∀ y ∈ ball p ε, y ≠ p → f y ≠ 0 := by
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (inter_mem hV h)
  exact ⟨ε, hε, fun y hy => (hεs hy).1, fun y hy hyp => (hεs hy).2 hyp⟩

theorem disk_riemannHilbert_eq_zero_of_zeros_aux (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℕ)
    (hk : HasLoopWind φ k) (w : ℂ → ℂ) (hw : ContDiffOn ℝ ∞ w (closedBall 0 1))
    (heq : ∀ z ∈ ball (0 : ℂ) 1, ds w z + Complex.I * dt w z + A z (w z) = 0)
    (hbd : ∀ t : ℝ, ∃ r : ℝ, w (ccwLoop 1 t) = r • φ t)
    (Z₁ Z₂ : Finset ℂ) (hZ₁ : ∀ z ∈ Z₁, z ∈ ball (0 : ℂ) 1) (hZ₂ : ∀ z ∈ Z₂, z ∈ sphere (0 : ℂ) 1)
    (hcard : 2 * k < 2 * Z₁.card + Z₂.card) (hzero : ∀ z ∈ Z₁ ∪ Z₂, w z = 0) :
    ∀ z ∈ closedBall (0 : ℂ) 1, w z = 0 := by
  classical
  have hper : Function.Periodic φ 1 := hk.2.1
  have hφ0 : ∀ t, φ t ≠ 0 := hk.2.2.1
  obtain ⟨MA, hMA⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hA.continuousOn
  have hwd : ∀ z ∈ ball (0 : ℂ) 1,
      ‖fderiv ℝ w z 1 + Complex.I * fderiv ℝ w z Complex.I‖ ≤ MA * ‖w z‖ := by
    intro z hz
    have h2 : fderiv ℝ w z 1 + Complex.I * fderiv ℝ w z Complex.I = -(A z (w z)) := by
      have := heq z hz
      simp only [ds, dt] at this
      linear_combination this
    rw [h2, norm_neg]
    exact ((A z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hMA z (ball_subset_closedBall hz)) (norm_nonneg _))
  rcases eq_zero_or_eventually_ne_zero_of_norm_dbar_le w (ball 0 1) isOpen_ball
      (convex_ball 0 1).isPreconnected (hw.mono ball_subset_closedBall) MA hwd with h0 | hiso
  · intro z hz
    have := Set.EqOn.of_subset_closure (f := w) (g := fun _ => (0 : ℂ)) (s := ball 0 1)
      (t := closedBall 0 1) h0 hw.continuousOn continuousOn_const ball_subset_closedBall
      (by rw [closure_ball 0 one_ne_zero])
    exact this hz
  exfalso
  obtain ⟨hgs, hgreal, hgb⟩ := disk_riemannHilbert_conj_phase_mul A hA φ hφ hper hφ0 w hw heq hbd
  -- the gauged function and its reflection
  obtain ⟨g, hgdef⟩ : ∃ g : ℂ → ℂ, g = fun z => starRingEnd ℂ (φ (arg z / (2 * π))) * w z :=
    ⟨_, rfl⟩
  have hgz : ∀ z, g z = starRingEnd ℂ (φ (arg z / (2 * π))) * w z := fun z => by rw [hgdef]
  rw [← hgdef] at hgs
  have hgreal' : ∀ z ∈ sphere (0 : ℂ) 1, (g z).im = 0 := fun z hz => by
    rw [hgz]; exact hgreal z hz
  have hgb' : ∀ a > (0 : ℝ), ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, a ≤ ‖z‖ →
      ‖fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I‖ ≤ C * ‖g z‖ := by
    subst hgdef; exact hgb
  have hgz0 : ∀ z, g z = 0 ↔ w z = 0 := fun z => by
    rw [hgz, mul_eq_zero, or_iff_right]
    simpa using hφ0 _
  set σ : ℂ → ℂ := fun z => (starRingEnd ℂ z)⁻¹ with hσ
  have hσσ : ∀ z, σ (σ z) = z := rhu_inv_conj_inv_conj
  have hσn : ∀ z, ‖σ z‖ = ‖z‖⁻¹ := rhu_norm_inv_conj
  obtain ⟨G, hGdef⟩ : ∃ G : ℂ → ℂ,
      G = fun z => if ‖z‖ ≤ 1 then g z else starRingEnd ℂ (g (starRingEnd ℂ z)⁻¹) := ⟨_, rfl⟩
  have hGin : ∀ z, ‖z‖ ≤ 1 → G z = g z := fun z hz => by simp [hGdef, hz]
  have hGout : ∀ z, 1 < ‖z‖ → G z = starRingEnd ℂ (g (σ z)) := fun z hz => by
    simp [hGdef, not_le.2 hz, hσ]
  -- continuity of `g` away from `0` in the open disk
  have hgU : ContDiffOn ℝ ∞ g (ball 0 1 \ {0}) :=
    hgs.mono (diff_subset_diff_left ball_subset_closedBall)
  have hgUo : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hgcont : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → ContinuousAt g z := fun z hz hz0 =>
    hgU.continuousOn.continuousAt (hgUo.mem_nhds ⟨hz, hz0⟩)
  ------------------------------------------------------------------------------------------
  -- boundary points
  have hbdry : ∀ z₁ ∈ sphere (0 : ℂ) 1, ∃ ρ > (0 : ℝ), ContinuousOn G (ball z₁ ρ) ∧
      (G z₁ = 0 → ∃ m : ℕ, 1 ≤ m ∧ ∃ r > (0 : ℝ), (∀ z ∈ ball z₁ r, z ≠ z₁ → G z ≠ 0) ∧
        ∀ ρ' ∈ Ioo 0 r, HasLoopWind (fun t => G (z₁ + ccwLoop ρ' t)) m) := by
    intro z₁ hz₁
    have hz₁n : ‖z₁‖ = 1 := by simpa using hz₁
    obtain ⟨C, hC⟩ := hgb' (1 / 2) (by norm_num)
    have hnorm : ∀ z ∈ ball z₁ (1 / 2), (1 / 2 : ℝ) ≤ ‖z‖ := by
      intro z hz
      have h1 := norm_sub_norm_le z₁ z
      rw [mem_ball, dist_eq_norm, norm_sub_rev] at hz
      linarith
    have hsub : closedBall (0 : ℂ) 1 ∩ ball z₁ (1 / 2) ⊆ closedBall 0 1 \ {0} := by
      rintro z ⟨h1, h2⟩
      refine ⟨h1, fun h => ?_⟩
      have := hnorm z h2
      rw [mem_singleton_iff.1 h, norm_zero] at this
      linarith
    obtain ⟨ρ, hρ, K, M', hlip, hM'⟩ := exists_lipschitzOnWith_reflect_of_norm_dbar_le g z₁ hz₁
      (1 / 2) (by norm_num) ((hgs.mono hsub).of_le (by norm_num)) C
      (fun z hz => hC z hz.1 (hnorm z hz.2)) (fun z hz => hgreal' z hz.1)
    rw [← hGdef] at hlip hM'
    refine ⟨ρ, hρ, hlip.continuousOn, fun hG₁ => ?_⟩
    have hfreq : ∃ᶠ z in 𝓝 z₁, G z ≠ 0 := by
      by_contra hne
      rw [Filter.not_frequently] at hne
      simp only [not_not] at hne
      obtain ⟨ε, hε, hεG⟩ := Metric.eventually_nhds_iff_ball.1 hne
      set t : ℝ := min ε 1 / 2 with htdef
      have ht0 : 0 < t := by positivity
      have ht1 : t < 1 := by
        have : min ε 1 ≤ 1 := min_le_right _ _
        linarith
      have htε : t < ε := by
        have : min ε 1 ≤ ε := min_le_left _ _
        linarith
      set y : ℂ := ((1 - t : ℝ) : ℂ) * z₁ with hydef
      have hyn : ‖y‖ = 1 - t := by
        rw [hydef, norm_mul, hz₁n, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
      have hyd : ‖y - z₁‖ = t := by
        have : y - z₁ = ((-t : ℝ) : ℂ) * z₁ := by rw [hydef]; push_cast; ring
        rw [this, norm_mul, hz₁n, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_pos ht0]
      have hy : y ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hyn]; linarith
      have hyε : y ∈ ball z₁ ε := by rw [mem_ball, dist_eq_norm, hyd]; exact htε
      have hzy : ∀ᶠ x in 𝓝 y, w x = 0 := by
        filter_upwards [inter_mem (isOpen_ball.mem_nhds hyε) (isOpen_ball.mem_nhds hy)] with x hx
        have h := hεG x hx.1
        rw [hGin x (le_of_lt (mem_ball_zero_iff.1 hx.2))] at h
        exact (hgz0 x).1 h
      obtain ⟨x, h1, h2⟩ := ((hiso y hy).and (hzy.filter_mono nhdsWithin_le_nhds)).exists
      exact h1 h2
    obtain ⟨m, hm, r, hr, -, hisoG, hwind⟩ :=
      exists_hasLoopWind_of_lipschitzOnWith_norm_dbar_le G z₁ ρ hρ K hlip M' hM' hG₁ hfreq
    exact ⟨m, hm, r, hr, hisoG, hwind⟩
  ------------------------------------------------------------------------------------------
  -- zeros of `w` on the closed disk are isolated, hence finite
  have hisoW : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ ε > (0 : ℝ),
      ∀ y ∈ ball z ε ∩ closedBall (0 : ℂ) 1, y ≠ z → w y ≠ 0 := by
    intro z hz
    by_cases hwz : w z = 0
    · rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hz1 | hz1
      · obtain ⟨ε, hε, -, hε'⟩ := rhu_exists_ball_of_eventually (f := w)
          (univ_mem) (hiso z (mem_ball_zero_iff.2 hz1))
        exact ⟨ε, hε, fun y hy hyz => hε' y hy.1 hyz⟩
      · have hzs : z ∈ sphere (0 : ℂ) 1 := by simpa using hz1
        obtain ⟨ρ, hρ, -, hG⟩ := hbdry z hzs
        obtain ⟨m, -, r, hr, hisoG, -⟩ := hG (by rw [hGin z hz1.le, hgz0]; exact hwz)
        refine ⟨r, hr, fun y hy hyz h => hisoG y hy.1 hyz ?_⟩
        rw [hGin y (mem_closedBall_zero_iff.1 hy.2), hgz0]; exact h
    · have hcw : ContinuousWithinAt w (closedBall 0 1) z := hw.continuousOn z hz
      have := hcw.eventually_ne hwz
      obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 this
      exact ⟨ε, hε, fun y hy _ => hεs hy⟩
  set Zw : Set ℂ := closedBall (0 : ℂ) 1 ∩ w ⁻¹' {0} with hZw
  have hZwc : IsCompact Zw := (isCompact_closedBall 0 1).of_isClosed_subset
    (hw.continuousOn.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton)
    inter_subset_left
  have hZwf : Zw.Finite := by
    choose! ε hε hεs using hisoW
    obtain ⟨t, ht, hcov⟩ := hZwc.elim_nhds_subcover (fun z => ball z (ε z))
      (fun z hz => ball_mem_nhds z (hε z hz.1))
    refine t.finite_toSet.subset fun y hy => ?_
    obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.1 (hcov hy)
    by_contra hyt
    have hne : y ≠ z := fun h => hyt (h ▸ hzt)
    exact hεs z (ht z hzt).1 y ⟨hyz, hy.1⟩ hne hy.2
  set ZF : Finset ℂ := hZwf.toFinset with hZF
  have hmemZF : ∀ z, z ∈ ZF ↔ ‖z‖ ≤ 1 ∧ w z = 0 := fun z => by
    simp [hZF, hZw]
  -- a radius `a` with no zero of `w` on the circle `|z| = a`
  obtain ⟨a, ha, haN⟩ := (Set.Ioo_infinite (zero_lt_one' ℝ)).exists_notMem_finset
    (ZF.image fun z => ‖z‖)
  have ha0 : 0 < a := ha.1
  have ha1 : a < 1 := ha.2
  have hsphA : ∀ z, ‖z‖ = a → w z ≠ 0 := by
    intro z hz hwz
    exact haN (Finset.mem_image.2 ⟨z, (hmemZF z).2 ⟨by linarith, hwz⟩, hz⟩)
  set b : ℝ := a⁻¹ with hbdef
  have hb1 : 1 < b := by rw [hbdef]; exact one_lt_inv₀ ha0 |>.2 ha1
  have hb0 : 0 < b := by linarith
  ------------------------------------------------------------------------------------------
  -- local winding numbers of `w` at interior zeros
  have hwint : ∀ p, p ∈ ball (0 : ℂ) 1 → w p = 0 → ∃ m : ℕ, 1 ≤ m ∧ ∃ r > (0 : ℝ),
      ∀ ρ ∈ Ioo 0 r, HasLoopWind (fun t => w (p + ccwLoop ρ t)) m := by
    intro p hp hp0
    obtain ⟨ε, hε, hεV, hε'⟩ := rhu_exists_ball_of_eventually (isOpen_ball.mem_nhds hp) (hiso p hp)
    obtain ⟨m, hm, r, hr, hw'⟩ := exists_hasLoopWind_of_norm_dbar_le w (ball p ε) isOpen_ball
      ((hw.mono ball_subset_closedBall).mono hεV) MA (fun z hz => hwd z (hεV hz)) p
      (mem_ball_self hε) hp0 (fun z hz hz0 => by
        by_contra h; exact hε' z hz h hz0)
    exact ⟨m, hm, r, hr, hw'⟩
  -- the annulus zeros of `G`
  set T₁ : Finset ℂ := ZF.filter fun z => a < ‖z‖ with hT₁
  set T₂ : Finset ℂ := ZF.filter fun z => a < ‖z‖ ∧ ‖z‖ < 1 with hT₂
  set PA : Finset ℂ := T₁ ∪ T₂.image σ with hPA
  have hσcont : ∀ z, z ≠ 0 → ContinuousAt σ z := fun z hz =>
    (Complex.continuous_conj.continuousAt).inv₀ (by simpa using hz)
  have hσs : ContDiffOn ℝ ∞ σ {0}ᶜ :=
    (contDiffOn_inv (𝕜 := ℝ) (𝕜' := ℂ)).comp
      Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffOn
      (fun z hz => by simpa using hz)
  have hGwind : ∀ p ∈ PA, ∃ m : ℕ, 1 ≤ m ∧ ∃ r > (0 : ℝ),
      ∀ ρ ∈ Ioo 0 r, HasLoopWind (fun t => G (p + ccwLoop ρ t)) m := by
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · obtain ⟨hpZ, hpa⟩ := Finset.mem_filter.1 hp
      obtain ⟨hp1, hp0⟩ := (hmemZF p).1 hpZ
      rcases hp1.lt_or_eq with hp1 | hp1
      · -- interior zero
        obtain ⟨C, hC⟩ := hgb' a ha0
        have hV : ball (0 : ℂ) 1 ∩ {z | a < ‖z‖} ∈ 𝓝 p :=
          inter_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hp1))
            ((isOpen_lt continuous_const continuous_norm).mem_nhds hpa)
        obtain ⟨ε, hε, hεV, hε'⟩ := rhu_exists_ball_of_eventually hV
          (hiso p (mem_ball_zero_iff.2 hp1))
        have hεU : ball p ε ⊆ ball 0 1 \ {0} := fun z hz => ⟨(hεV hz).1, fun h => by
          have := (hεV hz).2; simp only [mem_setOf_eq, mem_singleton_iff.1 h, norm_zero] at this
          linarith⟩
        obtain ⟨m, hm, r, hr, hg'⟩ := exists_hasLoopWind_of_norm_dbar_le g (ball p ε) isOpen_ball
          (hgU.mono hεU) C (fun z hz => hC z (hεV hz).1 (le_of_lt (hεV hz).2)) p
          (mem_ball_self hε) ((hgz0 p).2 hp0) (fun z hz hz0 => by
            by_contra h; exact hε' z hz h ((hgz0 z).1 hz0))
        refine ⟨m, hm, min r ε, lt_min hr hε, fun ρ hρ => ?_⟩
        have hfun : (fun t => G (p + ccwLoop ρ t)) = fun t => g (p + ccwLoop ρ t) := by
          funext t
          refine hGin _ (le_of_lt (mem_ball_zero_iff.1 (hεV ?_).1))
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, rhu_norm_ccwLoop ρ t hρ.1.le]
          exact hρ.2.trans_le (min_le_right _ _)
        rw [hfun]
        exact hg' ρ ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩
      · -- boundary zero
        obtain ⟨ρ, -, -, hG⟩ := hbdry p (by simpa using hp1)
        obtain ⟨m, hm, r, hr, -, hwind⟩ := hG (by rw [hGin p hp1.le, hgz0]; exact hp0)
        exact ⟨m, hm, r, hr, hwind⟩
    · -- reflected zero
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨hqZ, hqa, hq1⟩ := Finset.mem_filter.1 hq
      obtain ⟨-, hq0⟩ := (hmemZF q).1 hqZ
      have hqn0 : q ≠ 0 := by intro h; rw [h, norm_zero] at hqa; linarith
      have hσq1 : 1 < ‖σ q‖ := by rw [hσn]; exact one_lt_inv₀ (norm_pos_iff.2 hqn0) |>.2 hq1
      have hσq0 : σ q ≠ 0 := by intro h; rw [h, norm_zero] at hσq1; linarith
      obtain ⟨C, hC⟩ := hgb' a ha0
      have hV : ball (0 : ℂ) 1 ∩ {z | a < ‖z‖} ∈ 𝓝 q :=
        inter_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hq1))
          ((isOpen_lt continuous_const continuous_norm).mem_nhds hqa)
      obtain ⟨δ, hδ, hδV, hδ'⟩ := rhu_exists_ball_of_eventually hV
        (hiso q (mem_ball_zero_iff.2 hq1))
      have hpre : σ ⁻¹' ball q δ ∈ 𝓝 (σ q) := by
        apply hσcont (σ q) hσq0
        rw [hσσ]; exact ball_mem_nhds q hδ
      obtain ⟨ε₀, hε₀, hε₀s⟩ := Metric.mem_nhds_iff.1 hpre
      set ε : ℝ := min ε₀ (‖σ q‖ - 1) with hεdef
      have hε : 0 < ε := lt_min hε₀ (by linarith)
      have hball1 : ∀ z ∈ ball (σ q) ε, 1 < ‖z‖ := by
        intro z hz
        have h1 := norm_sub_norm_le (σ q) z
        rw [mem_ball, dist_eq_norm, norm_sub_rev] at hz
        have : ε ≤ ‖σ q‖ - 1 := min_le_right _ _
        linarith
      have hballσ : ∀ z ∈ ball (σ q) ε, σ z ∈ ball q δ := fun z hz =>
        hε₀s (ball_subset_ball (min_le_left _ _) hz)
      have hz0 : ∀ z ∈ ball (σ q) ε, z ≠ 0 := fun z hz h => by
        have := hball1 z hz; rw [h, norm_zero] at this; linarith
      set g' : ℂ → ℂ := fun z => starRingEnd ℂ (g (σ z)) with hg'def
      have hg's : ContDiffOn ℝ ∞ g' (ball (σ q) ε) := by
        have h1 : ContDiffOn ℝ ∞ (fun z => g (σ z)) (ball (σ q) ε) :=
          hgU.comp (hσs.mono fun z hz => hz0 z hz) fun z hz => by
            have := hδV (hballσ z hz)
            refine ⟨this.1, fun h => ?_⟩
            have h2 := this.2
            simp only [mem_setOf_eq, mem_singleton_iff.1 h, norm_zero] at h2
            linarith
        exact Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn h1
      have hg'b : ∀ z ∈ ball (σ q) ε,
          ‖fderiv ℝ g' z 1 + Complex.I * fderiv ℝ g' z Complex.I‖ ≤ C * ‖g' z‖ := by
        intro z hz
        have hσz := hδV (hballσ z hz)
        have hgd : DifferentiableAt ℝ g (σ z) :=
          (hgU.contDiffAt (hgUo.mem_nhds ⟨hσz.1, fun h => by
            have h2 := hσz.2
            simp only [mem_setOf_eq, mem_singleton_iff.1 h, norm_zero] at h2
            linarith⟩)).differentiableAt (by norm_num)
        obtain ⟨-, hdb⟩ := dbar_conj_comp_inv_conj g z (hz0 z hz) hgd
        rw [hg'def]
        simp only [hσ] at hdb ⊢
        rw [hdb, norm_mul, norm_neg, norm_pow, Complex.norm_conj]
        have hs1 : ‖(starRingEnd ℂ z)⁻¹‖ ^ 2 ≤ 1 := by
          have := hσz.1; rw [mem_ball_zero_iff] at this
          have h0 := norm_nonneg ((starRingEnd ℂ z)⁻¹)
          change ‖σ z‖ < 1 at this
          nlinarith
        have hb := hC _ hσz.1 (le_of_lt hσz.2)
        calc ‖(starRingEnd ℂ z)⁻¹‖ ^ 2 *
              ‖fderiv ℝ g (starRingEnd ℂ z)⁻¹ 1 + I * fderiv ℝ g (starRingEnd ℂ z)⁻¹ I‖
            ≤ 1 * ‖fderiv ℝ g (starRingEnd ℂ z)⁻¹ 1 + I * fderiv ℝ g (starRingEnd ℂ z)⁻¹ I‖ :=
              mul_le_mul_of_nonneg_right hs1 (norm_nonneg _)
          _ ≤ C * ‖g (starRingEnd ℂ z)⁻¹‖ := by rw [one_mul]; exact hb
          _ = C * ‖starRingEnd ℂ (g (starRingEnd ℂ z)⁻¹)‖ := by rw [Complex.norm_conj]
      have hg'iso : ∀ z ∈ ball (σ q) ε, g' z = 0 → z = σ q := by
        intro z hz h
        have h' : w (σ z) = 0 := by
          rw [← hgz0]; simpa [hg'def] using h
        by_contra hne
        have : σ z ≠ q := fun h2 => hne (by rw [← h2, hσσ])
        exact hδ' (σ z) (hballσ z hz) this h'
      have hg'0 : g' (σ q) = 0 := by
        simp only [hg'def, hσσ, map_eq_zero]; exact (hgz0 q).2 hq0
      obtain ⟨m, hm, r, hr, hg'w⟩ := exists_hasLoopWind_of_norm_dbar_le g' (ball (σ q) ε)
        isOpen_ball hg's C hg'b (σ q) (mem_ball_self hε) hg'0 hg'iso
      refine ⟨m, hm, min r ε, lt_min hr hε, fun ρ hρ => ?_⟩
      have hfun : (fun t => G (σ q + ccwLoop ρ t)) = fun t => g' (σ q + ccwLoop ρ t) := by
        funext t
        refine hGout _ (hball1 _ ?_)
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, rhu_norm_ccwLoop ρ t hρ.1.le]
        exact hρ.2.trans_le (min_le_right _ _)
      rw [hfun]
      exact hg'w ρ ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩
  choose! mG hmG1 rG hrG hmGw using hGwind
  ------------------------------------------------------------------------------------------
  -- the winding of `w` on the circle `|z| = a`
  set PI : Finset ℂ := ZF.filter fun z => ‖z‖ < a with hPI
  have hPIw : ∀ p ∈ PI, p ∈ ball (0 : ℂ) 1 ∧ w p = 0 := fun p hp => by
    obtain ⟨hpZ, hpa⟩ := Finset.mem_filter.1 hp
    exact ⟨mem_ball_zero_iff.2 (hpa.trans ha1), ((hmemZF p).1 hpZ).2⟩
  choose! mw hmw1 rw' hrw hmww using hwint
  have hWa : HasLoopWind (fun t => w (0 + ccwLoop a t)) (∑ p ∈ PI, (mw p : ℤ)) := by
    refine hasLoopWind_ccwLoop_eq_sum w PI 0 a ha0 (fun p hp => ?_) ?_ ?_ (fun p => (mw p : ℤ)) ?_
    · exact mem_ball_zero_iff.2 (Finset.mem_filter.1 hp).2
    · exact (hw.continuousOn.mono (closedBall_subset_closedBall ha1.le)).mono diff_subset
    · rintro z ⟨hz, hzP⟩ hwz
      have hza : ‖z‖ ≤ a := mem_closedBall_zero_iff.1 hz
      have hzlt : ‖z‖ < a := lt_of_le_of_ne hza (fun h => hsphA z h hwz)
      exact hzP (Finset.mem_filter.2 ⟨(hmemZF z).2 ⟨by linarith, hwz⟩, hzlt⟩)
    · intro p hp
      obtain ⟨h1, h2⟩ := hPIw p hp
      exact ⟨rw' p, hrw p h1 h2, fun ρ hρ => hmww p h1 h2 ρ hρ⟩
  set Wa : ℤ := ∑ p ∈ PI, (mw p : ℤ) with hWadef
  -- the windings of `G` on the two boundary circles of the annulus
  have hφloop : ∀ R > (0 : ℝ), ∀ t, φ (arg (ccwLoop R t) / (2 * π)) = φ t :=
    fun R hR t => rhu_phase_ccwLoop φ hper R hR t
  have hinner : HasLoopWind (fun t => G (ccwLoop a t)) (-(k : ℤ) + Wa) := by
    have h1 := hasLoopWind_mul (hasLoopWind_conj hk) hWa
    have hfun : (fun t => G (ccwLoop a t)) =
        fun t => starRingEnd ℂ (φ t) * w (0 + ccwLoop a t) := by
      funext t
      rw [zero_add, hGin _ (by rw [rhu_norm_ccwLoop a t ha0.le]; exact ha1.le), hgz,
        hφloop a ha0 t]
    rw [hfun]; exact h1
  have houter : HasLoopWind (fun t => G (ccwLoop b t)) (-(-(k : ℤ) + Wa)) := by
    have h1 := hasLoopWind_conj (hasLoopWind_mul (hasLoopWind_conj hk) hWa)
    have hfun : (fun t => G (ccwLoop b t)) =
        fun t => starRingEnd ℂ (starRingEnd ℂ (φ t) * w (0 + ccwLoop a t)) := by
      funext t
      rw [hGout _ (by rw [rhu_norm_ccwLoop b t hb0.le]; exact hb1)]
      simp only [hσ]
      rw [rhu_inv_conj_ccwLoop b t hb0, hbdef, inv_inv, hgz, hφloop a ha0 t, zero_add]
    rw [hfun]; exact h1
  -- the annulus count
  have hPAn : ∀ p ∈ PA, a < ‖p‖ ∧ ‖p‖ < b := by
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · obtain ⟨hpZ, hpa⟩ := Finset.mem_filter.1 hp
      exact ⟨hpa, ((hmemZF p).1 hpZ).1.trans_lt hb1⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨-, hqa, hq1⟩ := Finset.mem_filter.1 hq
      have hqpos : 0 < ‖q‖ := ha0.trans hqa
      rw [hσn]
      exact ⟨ha1.trans (one_lt_inv₀ hqpos |>.2 hq1), (inv_lt_inv₀ hqpos ha0).2 hqa⟩
  have hGcont : ∀ z : ℂ, z ≠ 0 → ContinuousAt G z := by
    intro z hz0
    rcases lt_trichotomy ‖z‖ 1 with h | h | h
    · have : G =ᶠ[𝓝 z] g := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h)] with y hy
        exact hGin y (mem_ball_zero_iff.1 hy).le
      exact (hgcont z (mem_ball_zero_iff.2 h) hz0).congr this.symm
    · obtain ⟨ρ, hρ, hc, -⟩ := hbdry z (by simpa using h)
      exact hc.continuousAt (ball_mem_nhds z hρ)
    · have : G =ᶠ[𝓝 z] fun y => starRingEnd ℂ (g (σ y)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with y hy
        exact hGout y hy
      refine ContinuousAt.congr ?_ this.symm
      have hzpos : 0 < ‖z‖ := by linarith
      have hσz : σ z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, hσn]; exact inv_lt_one_of_one_lt₀ h
      have hσz0 : σ z ≠ 0 := by
        intro h'; have := hσn z; rw [h', norm_zero] at this
        exact (inv_pos.2 hzpos).ne' this.symm
      exact Complex.continuous_conj.continuousAt.comp
        ((hgcont (σ z) hσz hσz0).comp (hσcont z hz0))
  have hann := hasLoopWind_ccwLoop_annulus_eq_add_sum G PA a b ha0 (by linarith) hPAn
    (fun z hz => (hGcont z (fun h => by
      have := hz.1.1; rw [h, norm_zero] at this; linarith)).continuousWithinAt)
    (by
      rintro z ⟨⟨hza, hzb⟩, hzP⟩ hGz
      apply hzP
      rcases le_or_gt ‖z‖ 1 with h | h
      · rw [hGin z h, hgz0] at hGz
        have : a < ‖z‖ := lt_of_le_of_ne hza (fun he => hsphA z he.symm hGz)
        exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨(hmemZF z).2 ⟨h, hGz⟩, this⟩)
      · rw [hGout z h, map_eq_zero, hgz0] at hGz
        have hzpos : 0 < ‖z‖ := by linarith
        have hσ1 : ‖σ z‖ < 1 := by rw [hσn]; exact inv_lt_one_of_one_lt₀ h
        have hσa : a ≤ ‖σ z‖ := by rw [hσn]; exact (le_inv_comm₀ ha0 hzpos).2 hzb
        have hσa' : a < ‖σ z‖ := lt_of_le_of_ne hσa (fun he => hsphA (σ z) he.symm hGz)
        exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨σ z, Finset.mem_filter.2
          ⟨(hmemZF _).2 ⟨hσ1.le, hGz⟩, hσa', hσ1⟩, hσσ z⟩))
    (-(k : ℤ) + Wa) hinner (fun p => (mG p : ℤ))
    (fun p hp => ⟨rG p, hrG p hp, fun ρ hρ => hmGw p hp ρ hρ⟩)
  have heqW := hasLoopWind_unique houter hann
  ------------------------------------------------------------------------------------------
  -- counting
  have hsumA : (PA.card : ℤ) ≤ ∑ p ∈ PA, (mG p : ℤ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_le_sum fun p hp => by exact_mod_cast hmG1 p hp
  have hsumI : (PI.card : ℤ) ≤ Wa := by
    rw [hWadef, Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_le_sum fun p hp => by exact_mod_cast hmw1 p (hPIw p hp).1 (hPIw p hp).2
  set Y : Finset ℂ := Z₁.filter fun z => ¬ ‖z‖ < a with hY
  have hZ1card : (Z₁.filter fun z => ‖z‖ < a).card + Y.card = Z₁.card :=
    Finset.card_filter_add_card_filter_not _
  have hI : (Z₁.filter fun z => ‖z‖ < a).card ≤ PI.card := by
    refine Finset.card_le_card fun z hz => ?_
    obtain ⟨hz1, hza⟩ := Finset.mem_filter.1 hz
    exact Finset.mem_filter.2 ⟨(hmemZF z).2 ⟨(mem_ball_zero_iff.1 (hZ₁ z hz1)).le,
      hzero z (Finset.mem_union_left _ hz1)⟩, hza⟩
  have hYmem : ∀ z ∈ Y, a < ‖z‖ ∧ ‖z‖ < 1 ∧ w z = 0 := by
    intro z hz
    obtain ⟨hz1, hza⟩ := Finset.mem_filter.1 hz
    have hw0 := hzero z (Finset.mem_union_left _ hz1)
    have h1 := mem_ball_zero_iff.1 (hZ₁ z hz1)
    exact ⟨lt_of_le_of_ne (not_lt.1 hza) (fun he => hsphA z he.symm hw0), h1, hw0⟩
  have hA' : 2 * Y.card + Z₂.card ≤ PA.card := by
    have hdisj1 : Disjoint Y Z₂ := Finset.disjoint_left.2 fun z hzY hz2 => by
      have h1 := (hYmem z hzY).2.1
      have h2 : ‖z‖ = 1 := by simpa using hZ₂ z hz2
      linarith
    have hdisj2 : Disjoint (Y ∪ Z₂) (Y.image σ) := Finset.disjoint_left.2 fun z hz himg => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 himg
      have hy1 := hYmem y hy
      have hypos : 0 < ‖y‖ := ha0.trans hy1.1
      have hgt : 1 < ‖σ y‖ := by rw [hσn]; exact one_lt_inv₀ hypos |>.2 hy1.2.1
      rcases Finset.mem_union.1 hz with hz | hz
      · have := (hYmem _ hz).2.1; linarith
      · have : ‖σ y‖ = 1 := by simpa using hZ₂ _ hz
        linarith
    have hsub : (Y ∪ Z₂) ∪ Y.image σ ⊆ PA := by
      intro z hz
      rcases Finset.mem_union.1 hz with hz | hz
      · refine Finset.mem_union_left _ ?_
        rcases Finset.mem_union.1 hz with hz | hz
        · obtain ⟨h1, h2, h3⟩ := hYmem z hz
          exact Finset.mem_filter.2 ⟨(hmemZF z).2 ⟨h2.le, h3⟩, h1⟩
        · have h1 : ‖z‖ = 1 := by simpa using hZ₂ z hz
          exact Finset.mem_filter.2 ⟨(hmemZF z).2 ⟨h1.le, hzero z (Finset.mem_union_right _ hz)⟩,
            by rw [h1]; exact ha1⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨h1, h2, h3⟩ := hYmem y hy
        exact Finset.mem_union_right _ (Finset.mem_image.2
          ⟨y, Finset.mem_filter.2 ⟨(hmemZF y).2 ⟨h2.le, h3⟩, h1, h2⟩, rfl⟩)
    have hcardimg : (Y.image σ).card = Y.card :=
      Finset.card_image_of_injective _ (Function.LeftInverse.injective hσσ)
    calc 2 * Y.card + Z₂.card = ((Y ∪ Z₂) ∪ Y.image σ).card := by
          rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
            hcardimg]
          ring
      _ ≤ PA.card := Finset.card_le_card hsub
  have hcardZ : (2 * k : ℤ) < 2 * Z₁.card + Z₂.card := by exact_mod_cast hcard
  have hI' : ((Z₁.filter fun z => ‖z‖ < a).card : ℤ) ≤ PI.card := by exact_mod_cast hI
  have hA'' : (2 * Y.card + Z₂.card : ℤ) ≤ PA.card := by exact_mod_cast hA'
  have hZ1card' : ((Z₁.filter fun z => ‖z‖ < a).card : ℤ) + Y.card = Z₁.card := by
    exact_mod_cast hZ1card
  linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℕ)
    (hk : HasLoopWind φ k) (w : ℂ → ℂ) (hw : ContDiffOn ℝ ∞ w (closedBall 0 1))
    (heq : ∀ z ∈ ball (0 : ℂ) 1, ds w z + Complex.I * dt w z + A z (w z) = 0)
    (hbd : ∀ t : ℝ, ∃ r : ℝ, w (ccwLoop 1 t) = r • φ t)
    (Z₁ Z₂ : Finset ℂ) (hZ₁ : ∀ z ∈ Z₁, z ∈ ball (0 : ℂ) 1) (hZ₂ : ∀ z ∈ Z₂, z ∈ sphere (0 : ℂ) 1)
    (hcard : 2 * k < 2 * Z₁.card + Z₂.card) (hzero : ∀ z ∈ Z₁ ∪ Z₂, w z = 0) :
    ∀ z ∈ closedBall (0 : ℂ) 1, w z = 0 :=
  disk_riemannHilbert_eq_zero_of_zeros_aux A hA φ hφ k hk w hw heq hbd Z₁ Z₂ hZ₁ hZ₂ hcard hzero
