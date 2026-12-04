-- Prove2me | solution 1 for FiniteEnergyPlane.contDiffOn_halfDisk_of_isJHolomorphicOn_of_puncture
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T10:07:45.59254+00:00
-- url     : https://prove2.me/submissions/075c5aac-7cbe-4a63-a8a2-c8aa574bb11a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_6c.hex_08.Thm_FiniteEnergyPlane_exists_lintegral_halfDisk_le_rpow_of_puncture
import Theorems.hex_bd.hex_1d.Thm_FiniteEnergyPlane_lintegral_rpow_lt_top_of_norm_mul_le
import Theorems.hex_f9.hex_e1.Thm_FiniteEnergyPlane_eLpNorm_fderiv_fderiv_halfDisk_lt_top_of_isJHolomorphicOn
import Theorems.hex_ec.hex_77.Thm_FiniteEnergyPlane_contDiffOn_one_halfDisk_of_eLpNorm_fderiv_fderiv_lt_top
import Theorems.hex_b5.hex_a4.Thm_FiniteEnergyPlane_contDiffOn_halfDisk_of_isJHolomorphicOn
import Theorems.hex_45.hex_9f.Thm_FiniteEnergyPlane_isJHolomorphicOn_comp_add_smul
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ContDiff.Operations



/-! CORE `contDiffOn_halfDisk_of_isJHolomorphicOn_of_puncture` 84887dad: sketch glue. -/

set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

theorem contDiffOn_halfDisk_of_isJHolomorphicOn_of_puncture_aux {E : Type*}
    [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (L : Submodule ℝ E) (ρ : ℝ) (hρ : 0 < ρ)
    (u : ℂ → E)
    (hc : ContinuousOn u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im})
    (hs : ContDiffOn ℝ ∞ u ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} \ {0}))
    (hhol : JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} u)
    (hmaps : Set.MapsTo u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} O)
    (hbdry : ∀ z : ℂ, ‖z‖ < ρ → z.im = 0 → u z ∈ L)
    (hL : ∀ z : ℂ, ‖z‖ < ρ → z.im = 0 → IsCompl L (L.map (J (u z) : E →ₗ[ℝ] E)))
    (hE : ∫⁻ z in {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) < ⊤)
    (hG : ∃ C : ℝ, ∀ z : ℂ, ‖z‖ < ρ → 0 < z.im → ‖z‖ * ‖fderiv ℝ u z‖ ≤ C) :
    ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ ∞ u {z : ℂ | ‖z‖ < r ∧ 0 ≤ z.im} := by
  -- energy decay on small half-disks
  obtain ⟨μ, hμ, r₁, hr₁, hr₁ρ, K, hdec⟩ :=
    exists_lintegral_halfDisk_le_rpow_of_puncture J O hJ L ρ hρ u hc hs hhol hmaps hbdry hL hE hG
  obtain ⟨C, hC⟩ := hG
  set p : ℝ := 2 + μ with hp_def
  have hp2 : 2 < p := by linarith
  have hS : MeasurableSet {z : ℂ | 0 < z.im} := measurableSet_lt measurable_const Complex.measurable_im
  have hset : ∀ s : ℝ, {z : ℂ | 0 < z.im} ∩ ball (0 : ℂ) s = {z : ℂ | ‖z‖ < s ∧ 0 < z.im} := by
    intro s; ext z; simp [mem_ball, dist_zero_right, and_comm]
  -- the gradient, cut off to the upper half-plane
  set g : ℂ → ℝ := Set.indicator {z : ℂ | 0 < z.im} (fun z => ‖fderiv ℝ u z‖) with hg_def
  have hgq : ∀ q : ℝ, 0 < q → ∀ z, ENNReal.ofReal (g z ^ q) =
      Set.indicator {z : ℂ | 0 < z.im} (fun z => ENNReal.ofReal (‖fderiv ℝ u z‖ ^ q)) z := by
    intro q hq z
    by_cases h : 0 < z.im
    · simp [hg_def, Set.indicator, h]
    · simp [hg_def, Set.indicator, h, Real.zero_rpow hq.ne']
  have hLint := lintegral_rpow_lt_top_of_norm_mul_le g (C := max C 0) (K := K) hr₁ hμ
    (fun z => Set.indicator_nonneg (fun _ _ => norm_nonneg _) z)
    ((measurable_fderiv ℝ u).norm.indicator hS).aemeasurable
    (by
      intro z _ hz
      by_cases h : 0 < z.im
      · simp only [hg_def, Set.indicator, Set.mem_setOf_eq, h, if_true]
        exact le_max_of_le_left (hC z (lt_of_lt_of_le hz hr₁ρ) h)
      · simp [hg_def, Set.indicator, h])
    (by
      intro s hs0 hsr
      have h2 : ∀ z, ENNReal.ofReal (g z ^ 2) = ENNReal.ofReal (g z ^ (2 : ℝ)) := by
        intro z; norm_cast
      simp_rw [h2, hgq 2 two_pos, setLIntegral_indicator hS, hset]
      have := hdec s hs0 hsr
      simpa only [Real.rpow_two] using this)
    p (by linarith) (by linarith)
  have hLint' : ∫⁻ z in {z : ℂ | ‖z‖ < r₁ ∧ 0 < z.im}, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ p) < ⊤ := by
    rw [← hset, ← setLIntegral_indicator hS]
    simpa only [hgq p (by linarith)] using hLint
  have hp0 : (0 : ℝ) < p := by linarith
  have hLp : eLpNorm (fderiv ℝ u) (ENNReal.ofReal p)
      (volume.restrict {z : ℂ | ‖z‖ < r₁ ∧ 0 < z.im}) < ⊤ := by
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simpa using hp0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun z => ?_)) hLint'
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  -- second derivatives in L^p on a smaller half-disk
  have hsub0 : ∀ r ≤ ρ, {z : ℂ | ‖z‖ < r ∧ 0 < z.im} ⊆ {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} \ {0} := by
    intro r hr z hz
    refine ⟨⟨lt_of_lt_of_le hz.1 hr, hz.2.le⟩, ?_⟩
    rintro rfl
    simp at hz
  have hsubP : ∀ r ≤ ρ, {z : ℂ | ‖z‖ < r ∧ 0 ≤ z.im} ⊆ {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} :=
    fun r hr z hz => ⟨lt_of_lt_of_le hz.1 hr, hz.2⟩
  have hsub0' : ∀ r ≤ ρ, {z : ℂ | ‖z‖ < r ∧ 0 < z.im} ⊆ {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} :=
    fun r hr z hz => ⟨lt_of_lt_of_le hz.1 hr, hz.2⟩
  have hW := eLpNorm_fderiv_fderiv_halfDisk_lt_top_of_isJHolomorphicOn p hp2 J O hJ L r₁ u
    (hc.mono (hsubP r₁ hr₁ρ)) (hs.mono (hsub0 r₁ hr₁ρ))
    (fun z hz => hhol z (hsub0' r₁ hr₁ρ hz)) (hmaps.mono_left (hsubP r₁ hr₁ρ))
    (fun z hz h0 => hbdry z (lt_of_lt_of_le hz hr₁ρ) h0)
    (fun z hz h0 => hL z (lt_of_lt_of_le hz hr₁ρ) h0) hLp (r₁ / 2) (by linarith)
  -- C¹ up to the boundary
  have hr₁2 : r₁ / 2 ≤ ρ := by linarith
  have hC1 := contDiffOn_one_halfDisk_of_eLpNorm_fderiv_fderiv_lt_top p hp2 (r₁ / 2) u
    (hc.mono (hsubP _ hr₁2))
    ((hs.mono (hsub0 _ hr₁2)).of_le (by norm_cast <;> exact le_top))
    (lt_of_le_of_lt (eLpNorm_mono_measure _ (Measure.restrict_mono_set _
      (fun z (hz : z ∈ {z : ℂ | ‖z‖ < r₁ / 2 ∧ 0 < z.im}) =>
        (⟨lt_of_lt_of_le hz.1 (by linarith), hz.2⟩ : z ∈ {z : ℂ | ‖z‖ < r₁ ∧ 0 < z.im})))) hLp)
    hW (r₁ / 4) (by linarith)
  -- smoothness, after rescaling to the unit half-disk
  set r₂ : ℝ := r₁ / 4 with hr₂_def
  have hr₂ : 0 < r₂ := by positivity
  have hr₂ρ : r₂ ≤ ρ := by linarith
  have hmem : ∀ z : ℂ, (‖(0 : ℂ) + r₂ • z‖ < r₂ ↔ ‖z‖ < 1) ∧
      ((0 + r₂ • z).im = r₂ * z.im) := by
    intro z
    refine ⟨?_, by simp⟩
    rw [zero_add, norm_smul, Real.norm_of_nonneg hr₂.le]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  set w : ℂ → E := fun z => u (0 + r₂ • z) with hw_def
  have haff : ContDiff ℝ ∞ (fun z : ℂ => (0 : ℂ) + r₂ • z) := by fun_prop
  have hmapsP : Set.MapsTo (fun z : ℂ => (0 : ℂ) + r₂ • z) {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im}
      {z : ℂ | ‖z‖ < r₂ ∧ 0 ≤ z.im} := by
    intro z hz
    refine ⟨(hmem z).1.2 hz.1, ?_⟩
    show 0 ≤ (0 + r₂ • z).im
    rw [(hmem z).2]; exact mul_nonneg hr₂.le hz.2
  have hw1 : ContDiffOn ℝ 1 w {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} :=
    hC1.comp (haff.of_le (by exact_mod_cast le_top)).contDiffOn hmapsP
  have hwhol : JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} w := by
    have h := (isJHolomorphicOn_comp_add_smul J {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} u hhol 0 r₂).1
    intro z hz
    refine h z ?_
    show ‖(0 : ℂ) + r₂ • z‖ < ρ ∧ 0 < (0 + r₂ • z).im
    rw [(hmem z).2]
    exact ⟨lt_of_lt_of_le ((hmem z).1.2 hz.1) hr₂ρ, mul_pos hr₂ hz.2⟩
  have hwmaps : Set.MapsTo w {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} O :=
    hmaps.comp (fun z hz => hsubP r₂ hr₂ρ (hmapsP hz))
  have hreal : ∀ z ∈ {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im}, z.im = 0 →
      ‖(0 : ℂ) + r₂ • z‖ < ρ ∧ (0 + r₂ • z).im = 0 := by
    intro z hz h0
    refine ⟨lt_of_lt_of_le ((hmem z).1.2 hz.1) hr₂ρ, ?_⟩
    rw [(hmem z).2, h0, mul_zero]
  have hwinf : ContDiffOn ℝ ∞ w {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} :=
    contDiffOn_halfDisk_of_isJHolomorphicOn J O hJ L w hw1 hwhol hwmaps
      (fun z hz h0 => hbdry _ (hreal z hz h0).1 (hreal z hz h0).2)
      (fun z hz h0 => hL _ (hreal z hz h0).1 (hreal z hz h0).2)
  refine ⟨r₂, hr₂, ?_⟩
  have hinv : ContDiff ℝ ∞ (fun z : ℂ => r₂⁻¹ • z) := by fun_prop
  have hmapsI : Set.MapsTo (fun z : ℂ => r₂⁻¹ • z) {z : ℂ | ‖z‖ < r₂ ∧ 0 ≤ z.im}
      {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} := by
    intro z hz
    have hz' : (0 : ℂ) + r₂ • (r₂⁻¹ • z) = z := by
      rw [zero_add, smul_smul, mul_inv_cancel₀ hr₂.ne', one_smul]
    refine ⟨(hmem _).1.1 (by rw [hz']; exact hz.1), ?_⟩
    have h2 := (hmem (r₂⁻¹ • z)).2
    rw [hz'] at h2
    have : 0 ≤ r₂ * (r₂⁻¹ • z).im := h2 ▸ hz.2
    exact (mul_nonneg_iff_of_pos_left hr₂).1 this
  refine (hwinf.comp hinv.contDiffOn hmapsI).congr ?_
  intro z _
  simp only [hw_def, Function.comp]
  rw [zero_add, smul_smul, mul_inv_cancel₀ hr₂.ne', one_smul]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (L : Submodule ℝ E) (ρ : ℝ) (hρ : 0 < ρ)
    (u : ℂ → E)
    (hc : ContinuousOn u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im})
    (hs : ContDiffOn ℝ ∞ u ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} \ {0}))
    (hhol : JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} u)
    (hmaps : Set.MapsTo u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} O)
    (hbdry : ∀ z : ℂ, ‖z‖ < ρ → z.im = 0 → u z ∈ L)
    (hL : ∀ z : ℂ, ‖z‖ < ρ → z.im = 0 → IsCompl L (L.map (J (u z) : E →ₗ[ℝ] E)))
    (hE : ∫⁻ z in {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) < ⊤)
    (hG : ∃ C : ℝ, ∀ z : ℂ, ‖z‖ < ρ → 0 < z.im → ‖z‖ * ‖fderiv ℝ u z‖ ≤ C) :
    ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ ∞ u {z : ℂ | ‖z‖ < r ∧ 0 ≤ z.im} :=
  contDiffOn_halfDisk_of_isJHolomorphicOn_of_puncture_aux J O hJ L ρ hρ u hc hs hhol hmaps hbdry hL hE hG
