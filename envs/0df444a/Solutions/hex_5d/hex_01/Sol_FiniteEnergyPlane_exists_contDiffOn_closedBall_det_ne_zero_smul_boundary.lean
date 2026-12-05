-- Prove2me | solution 1 for FiniteEnergyPlane.exists_contDiffOn_closedBall_det_ne_zero_smul_boundary
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T12:16:37.682586+00:00
-- url     : https://prove2.me/submissions/df8eec9d-1788-4eb5-9e55-6df7777aa713

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding
import Mathlib
import Theorems.hex_7e.hex_5c.Thm_FiniteEnergyPlane_exists_gauge_of_hasLoopWind
import Theorems.hex_81.hex_98.Thm_FiniteEnergyPlane_contDiffOn_comp_arg
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct



namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff Real

theorem frg_ccwLoop_contDiff : ContDiff ℝ ∞ (ccwLoop 1) := by
  unfold ccwLoop
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => ((2 * π * t : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  exact contDiff_const.mul (ContDiff.cexp (h1.mul (contDiff_const (c := Complex.I))))

theorem frg_norm_ccwLoop_one (s : ℝ) : ‖ccwLoop 1 s‖ = 1 := by
  simp only [ccwLoop, Complex.ofReal_one, one_mul]
  rw [Complex.norm_exp_ofReal_mul_I]

theorem frg_ccwLoop_periodic : Function.Periodic (ccwLoop 1) 1 := by
  intro t
  simp only [ccwLoop, Complex.ofReal_one, one_mul]
  rw [show (((2 * π * (t + 1) : ℝ)) : ℂ) * Complex.I =
      ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- A smooth `1`-periodic function on `ℝ` is the restriction to the unit circle of a smooth
function on `ℂ`. -/
theorem frg_exists_extension (μ : ℝ → ℂ) (hμ : ContDiff ℝ ∞ μ) (hper : Function.Periodic μ 1) :
    ∃ h : ℂ → ℂ, ContDiff ℝ ∞ h ∧ ∀ t, h (ccwLoop 1 t) = μ t := by
  let b : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  set H : ℂ → ℂ := fun ζ => ((1 - b ζ : ℝ) : ℂ) * μ (Complex.arg ζ / (2 * π)) with hHdef
  have hH : ContDiff ℝ ∞ H := by
    rw [contDiff_iff_contDiffAt]
    intro ζ
    by_cases hζ : ζ = 0
    · subst hζ
      have : H =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
        have : b x = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hx)
        simp [hHdef, this]
      exact contDiffAt_const.congr_of_eventuallyEq this
    · have hon : ContDiffOn ℝ ∞ H {0}ᶜ :=
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub b.contDiff)).contDiffOn).mul
          (contDiffOn_comp_arg hμ hper)
      exact hon.contDiffAt (isOpen_compl_singleton.mem_nhds hζ)
  refine ⟨H, hH, fun t => ?_⟩
  have hc1 : ccwLoop 1 t = Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) := by
    simp only [ccwLoop, Complex.ofReal_one, one_mul]
  have hb0 : b (ccwLoop 1 t) = 0 := b.zero_of_le_dist (by
    rw [dist_zero_right, frg_norm_ccwLoop_one]; norm_num)
  have harg : μ (Complex.arg (ccwLoop 1 t) / (2 * π)) = μ t := by
    rw [hc1, Complex.arg_exp_mul_I, ← self_sub_toIocDiv_zsmul, zsmul_eq_mul]
    have : (2 * π * t - (toIocDiv Real.two_pi_pos (-π) (2 * π * t) : ℝ) * (2 * π)) / (2 * π) =
        t - (toIocDiv Real.two_pi_pos (-π) (2 * π * t) : ℤ) * 1 := by
      field_simp
    rw [this, hper.sub_int_mul_eq]
  simp only [hHdef, hb0, sub_zero, Complex.ofReal_one, one_mul, harg]

theorem exists_contDiffOn_closedBall_det_ne_zero_smul_boundary_aux (τ : ℂ → ℂ × ℂ)
    (hτ : ContDiffOn ℝ ∞ τ (closedBall 0 1)) (hτ0 : ∀ z ∈ closedBall (0 : ℂ) 1, τ z ≠ 0)
    (w : ℝ → ℂ × ℂ) (hw : ContDiff ℝ ∞ w) (hwp : Function.Periodic w 1)
    (hwind : HasLoopWind
      (fun t => (τ (ccwLoop 1 t)).1 * (w t).2 - (τ (ccwLoop 1 t)).2 * (w t).1) 0) :
    ∃ ν : ℂ → ℂ × ℂ, ContDiffOn ℝ ∞ ν (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, (τ z).1 * (ν z).2 - (τ z).2 * (ν z).1 ≠ 0) ∧
      ∀ t : ℝ, ∃ r : ℝ, ν (ccwLoop 1 t) = r • w t := by
  set D := closedBall (0 : ℂ) 1 with hD
  have hmem : ∀ t, ccwLoop 1 t ∈ D := fun t => by simp [hD, frg_norm_ccwLoop_one]
  set φ : ℝ → ℂ := fun t => (τ (ccwLoop 1 t)).1 * (w t).2 - (τ (ccwLoop 1 t)).2 * (w t).1
    with hφdef
  have hτγ : ContDiff ℝ ∞ (fun t => τ (ccwLoop 1 t)) := hτ.comp_contDiff frg_ccwLoop_contDiff hmem
  have hφ : ContDiff ℝ ∞ φ :=
    ((hτγ.fst).mul hw.snd).sub ((hτγ.snd).mul hw.fst)
  obtain ⟨g, hg, hg0, hgφ⟩ := exists_gauge_of_hasLoopWind φ hφ 0 (by simpa using hwind)
  have hgγ : ContDiff ℝ ∞ (fun t => g (ccwLoop 1 t)) := hg.comp frg_ccwLoop_contDiff
  -- the real factor
  set s : ℝ → ℝ := fun t => (φ t / g (ccwLoop 1 t)).re with hsdef
  have hs : ContDiff ℝ ∞ s :=
    Complex.reCLM.contDiff.comp (by
      simpa only [div_eq_mul_inv] using hφ.mul (hgγ.inv (fun t => hg0 _)))
  have hφs : ∀ t, φ t = (s t : ℂ) * g (ccwLoop 1 t) ∧ s t ≠ 0 := by
    intro t
    obtain ⟨c, hc, hct⟩ := hgφ t
    simp only [pow_zero, mul_one, Complex.real_smul] at hct
    have hq : φ t / g (ccwLoop 1 t) = c := by
      rw [hct, mul_div_assoc, div_self (hg0 _), mul_one]
    have hst : s t = c := by simp only [hsdef, hq, Complex.ofReal_re]
    rw [hst]
    exact ⟨hct, hc⟩
  set r : ℝ → ℝ := fun t => (s t)⁻¹ with hrdef
  have hr : ContDiff ℝ ∞ r := hs.inv (fun t => (hφs t).2)
  -- the squared norm and the normal field `ν₀`
  set Nn : ℂ → ℂ := fun z =>
    (τ z).1 * starRingEnd ℂ (τ z).1 + (τ z).2 * starRingEnd ℂ (τ z).2 with hNdef
  have hNn : ∀ z, Nn z = ((Complex.normSq (τ z).1 + Complex.normSq (τ z).2 : ℝ) : ℂ) := by
    intro z
    simp only [hNdef, Complex.mul_conj]
    push_cast; ring
  have hN0 : ∀ z ∈ D, Nn z ≠ 0 := by
    intro z hz
    rw [hNn]
    have hpos : 0 < Complex.normSq (τ z).1 + Complex.normSq (τ z).2 := by
      have h := hτ0 z hz
      by_contra hle
      push_neg at hle
      have h1 := Complex.normSq_nonneg (τ z).1
      have h2 := Complex.normSq_nonneg (τ z).2
      have e1 : Complex.normSq (τ z).1 = 0 := by linarith
      have e2 : Complex.normSq (τ z).2 = 0 := by linarith
      exact h (Prod.ext (Complex.normSq_eq_zero.mp e1) (Complex.normSq_eq_zero.mp e2))
    exact_mod_cast hpos.ne'
  set ν₀ : ℂ → ℂ × ℂ := fun z => (-starRingEnd ℂ (τ z).2, starRingEnd ℂ (τ z).1) with hν₀def
  have hcj : ContDiff ℝ ∞ (fun z : ℂ => starRingEnd ℂ z) := Complex.conjCLE.contDiff
  have hτ1 : ContDiffOn ℝ ∞ (fun z => (τ z).1) D := contDiff_fst.comp_contDiffOn hτ
  have hτ2 : ContDiffOn ℝ ∞ (fun z => (τ z).2) D := contDiff_snd.comp_contDiffOn hτ
  have hNc : ContDiffOn ℝ ∞ Nn D :=
    (hτ1.mul (hcj.comp_contDiffOn hτ1)).add (hτ2.mul (hcj.comp_contDiffOn hτ2))
  have hν₀c : ContDiffOn ℝ ∞ ν₀ D :=
    ((hcj.comp_contDiffOn hτ2).neg).prodMk (hcj.comp_contDiffOn hτ1)
  -- the boundary coefficient
  set x : ℝ → ℂ × ℂ := fun t =>
    (r t : ℂ) • w t - (g (ccwLoop 1 t) / Nn (ccwLoop 1 t)) • ν₀ (ccwLoop 1 t) with hxdef
  set μ : ℝ → ℂ := fun t =>
    (starRingEnd ℂ (τ (ccwLoop 1 t)).1 * (x t).1 + starRingEnd ℂ (τ (ccwLoop 1 t)).2 * (x t).2) /
      Nn (ccwLoop 1 t) with hμdef
  have hNγ : ContDiff ℝ ∞ (fun t => Nn (ccwLoop 1 t)) := hNc.comp_contDiff frg_ccwLoop_contDiff hmem
  have hν₀γ : ContDiff ℝ ∞ (fun t => ν₀ (ccwLoop 1 t)) :=
    hν₀c.comp_contDiff frg_ccwLoop_contDiff hmem
  have hxc : ContDiff ℝ ∞ x :=
    ((Complex.ofRealCLM.contDiff.comp hr).smul hw).sub
      ((by
        have := hgγ.mul (hNγ.inv (fun t => hN0 _ (hmem t)))
        simp only [div_eq_mul_inv]; exact this :
          ContDiff ℝ ∞ (fun t => g (ccwLoop 1 t) / Nn (ccwLoop 1 t))).smul hν₀γ)
  have hμc : ContDiff ℝ ∞ μ :=
    by
      have := ((((hcj.comp hτγ.fst).mul hxc.fst).add ((hcj.comp hτγ.snd).mul hxc.snd))).mul
        (hNγ.inv (fun t => hN0 _ (hmem t)))
      rw [hμdef]; simp only [div_eq_mul_inv]; exact this
  have hμp : Function.Periodic μ 1 := fun t => by
    simp only [hμdef, hxdef, hrdef, hsdef, hφdef, frg_ccwLoop_periodic t, hwp t]
  obtain ⟨h, hh, hhb⟩ := frg_exists_extension μ hμc hμp
  -- the field
  refine ⟨fun z => (g z / Nn z) • ν₀ z + h z • τ z, ?_, ?_, ?_⟩
  · have hq : ContDiffOn ℝ ∞ (fun z => g z / Nn z) D := by
      have := hg.contDiffOn.mul (hNc.inv hN0)
      simp only [div_eq_mul_inv]; exact this
    exact (hq.smul hν₀c).add (hh.contDiffOn.smul hτ)
  · intro z hz
    have hdet : (τ z).1 * ((g z / Nn z) • ν₀ z + h z • τ z).2 -
        (τ z).2 * ((g z / Nn z) • ν₀ z + h z • τ z).1 = g z := by
      simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, hν₀def]
      have := hN0 z hz
      field_simp
      simp only [hNdef]
      ring
    rw [hdet]; exact hg0 z
  · intro t
    refine ⟨r t, ?_⟩
    set ζ := ccwLoop 1 t with hζ
    have hNζ := hN0 ζ (hmem t)
    -- `det(τ ζ, x t) = 0`
    have hdx : (τ ζ).1 * (x t).2 - (τ ζ).2 * (x t).1 = 0 := by
      have hφt : (τ ζ).1 * (w t).2 - (τ ζ).2 * (w t).1 = (s t : ℂ) * g ζ := (hφs t).1
      have hst : (s t : ℂ) ≠ 0 := by exact_mod_cast (hφs t).2
      simp only [hxdef, hrdef, Prod.smul_mk, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul, hν₀def]
      rw [← hζ]
      have e : (τ ζ).1 * ((((s t)⁻¹ : ℝ) : ℂ) * (w t).2 - g ζ / Nn ζ * starRingEnd ℂ (τ ζ).1) -
          (τ ζ).2 * ((((s t)⁻¹ : ℝ) : ℂ) * (w t).1 - g ζ / Nn ζ * -starRingEnd ℂ (τ ζ).2) =
          (((s t)⁻¹ : ℝ) : ℂ) * ((τ ζ).1 * (w t).2 - (τ ζ).2 * (w t).1) -
            g ζ / Nn ζ * Nn ζ := by
        simp only [hNdef]; ring
      rw [e, hφt, div_mul_cancel₀ _ hNζ]
      push_cast
      field_simp
      ring
    have hxμ : x t = μ t • τ ζ := by
      have hc1 : starRingEnd ℂ (τ ζ).1 * (τ ζ).1 + starRingEnd ℂ (τ ζ).2 * (τ ζ).2 = Nn ζ := by
        simp only [hNdef]; ring
      ext
      · simp only [hμdef, Prod.smul_fst, smul_eq_mul]
        rw [← hζ]
        field_simp
        linear_combination (-(starRingEnd ℂ (τ ζ).2)) * hdx + (x t).1 * hc1.symm
      · simp only [hμdef, Prod.smul_snd, smul_eq_mul]
        rw [← hζ]
        field_simp
        linear_combination (starRingEnd ℂ (τ ζ).1) * hdx + (x t).2 * hc1.symm
    have hx' : (r t : ℂ) • w t = (g ζ / Nn ζ) • ν₀ ζ + μ t • τ ζ := by
      rw [← hxμ]; simp only [hxdef]; rw [← hζ]; abel
    simp only
    rw [hhb t, ← hx']
    ext <;> simp [Complex.real_smul]

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem solution (τ : ℂ → ℂ × ℂ)
    (hτ : ContDiffOn ℝ ∞ τ (closedBall 0 1)) (hτ0 : ∀ z ∈ closedBall (0 : ℂ) 1, τ z ≠ 0)
    (w : ℝ → ℂ × ℂ) (hw : ContDiff ℝ ∞ w) (hwp : Function.Periodic w 1)
    (hwind : HasLoopWind
      (fun t => (τ (ccwLoop 1 t)).1 * (w t).2 - (τ (ccwLoop 1 t)).2 * (w t).1) 0) :
    ∃ ν : ℂ → ℂ × ℂ, ContDiffOn ℝ ∞ ν (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, (τ z).1 * (ν z).2 - (τ z).2 * (ν z).1 ≠ 0) ∧
      ∀ t : ℝ, ∃ r : ℝ, ν (ccwLoop 1 t) = r • w t :=
  exists_contDiffOn_closedBall_det_ne_zero_smul_boundary_aux τ hτ hτ0 w hw hwp hwind
