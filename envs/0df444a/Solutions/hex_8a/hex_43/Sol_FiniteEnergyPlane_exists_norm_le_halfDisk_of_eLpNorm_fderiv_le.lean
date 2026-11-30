-- Prove2me | solution 1 for FiniteEnergyPlane.exists_norm_le_halfDisk_of_eLpNorm_fderiv_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-30T14:37:43.378641+00:00
-- url     : https://prove2.me/submissions/03ada034-a387-4a6f-83e2-f4a934648ad3

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_65.hex_bf.Thm_JHolomorphic_enorm_sub_le_of_contDiffOn_ball
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.Complex.Basic



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

theorem exists_norm_le_halfDisk_of_eLpNorm_fderiv_le_aux {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (p : ℝ) (hp : 2 < p) (ρ : ℝ) (f : ℕ → ℂ → F) (N₀ : ℕ) :
    let D : Set ℂ := {z | ‖z‖ < ρ ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < ρ ∧ 0 < z.im}
    (∀ ν ≥ N₀, ContDiffOn ℝ 1 (f ν) D) →
    (∃ C : ℝ≥0, ∀ ν ≥ N₀, eLpNorm (f ν) (ENNReal.ofReal p) (volume.restrict D₀) ≤ C ∧
      eLpNorm (fderiv ℝ (f ν)) (ENNReal.ofReal p) (volume.restrict D₀) ≤ C) →
    ∀ r < ρ, ∃ M : ℝ, ∀ ν ≥ N₀, ∀ z ∈ D, ‖z‖ ≤ r → ‖f ν z‖ ≤ M := by
  intro D D₀ hf hC r hr
  obtain ⟨C, hC⟩ := hC
  obtain ⟨CO0, hCO0⟩ := JHolomorphic.enorm_sub_le_of_contDiffOn_ball (E := F) p hp
  set δ : ℝ := (ρ - r) / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set q : ℝ≥0∞ := ENNReal.ofReal p with hq
  have hq0 : q ≠ 0 := by rw [hq]; simp; linarith
  have hqt : q.toReal = p := ENNReal.toReal_ofReal (by linarith)
  -- the measure of a disc of radius `δ`
  set V : ℝ≥0∞ := volume (ball (0 : ℂ) δ) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos volume (0 : ℂ) hδ0).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  set W : ℝ≥0∞ := V ^ p⁻¹ with hW
  have hW0 : W ≠ 0 := by
    rw [hW]; exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hV0) hVt).ne'
  have hWt : W ≠ ⊤ := by
    rw [hW]; exact ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 (by linarith)) hVt
  set X : ℝ := max CO0 0 * δ ^ (1 - 2 / p) * C with hX
  set M : ℝ := X + ((C : ℝ≥0∞) / W).toReal with hM
  -- the interior bound
  have hint : ∀ ν ≥ N₀, ∀ z : ℂ, ‖z‖ < r + δ → 0 < z.im → ‖f ν z‖ ≤ M := by
    intro ν hν z hz hzi
    set c : ℂ := ⟨z.re, max z.im δ⟩ with hc
    have hcz : ‖c - z‖ ≤ δ := by
      have : c - z = ((max z.im δ - z.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hc]
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by simp)]
      rcases le_total z.im δ with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    have hzc : z ∈ ball c δ := by
      rw [mem_ball, dist_eq_norm]
      have : z - c = ((z.im - max z.im δ : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hc]
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_lt]
      constructor
      · rcases le_total z.im δ with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      · linarith [le_max_left z.im δ]
    have hBD : ball c δ ⊆ D₀ := by
      intro w hw
      rw [mem_ball, dist_eq_norm] at hw
      refine ⟨?_, ?_⟩
      · have h1 : ‖c‖ ≤ ‖z‖ + δ := by
          have := norm_le_insert' c z
          calc ‖c‖ = ‖z + (c - z)‖ := by ring_nf
            _ ≤ ‖z‖ + ‖c - z‖ := norm_add_le _ _
            _ ≤ ‖z‖ + δ := by linarith
        calc ‖w‖ = ‖c + (w - c)‖ := by ring_nf
          _ ≤ ‖c‖ + ‖w - c‖ := norm_add_le _ _
          _ < ρ := by linarith
      · have h1 := Complex.abs_im_le_norm (w - c)
        rw [Complex.sub_im] at h1
        have h2 : c.im = max z.im δ := rfl
        have h3 := neg_abs_le (w.im - c.im)
        linarith [le_max_right z.im δ]
    have hBDD : ball c δ ⊆ D := fun w hw => ⟨(hBD hw).1, (hBD hw).2.le⟩
    have hfB : ContDiffOn ℝ 1 (f ν) (ball c δ) := (hf ν hν).mono hBDD
    have hcont : ContinuousOn (f ν) (ball c δ) := hfB.continuousOn
    obtain ⟨hC1, hC2⟩ := hC ν hν
    -- oscillation on the disc
    have hosc : ∀ w ∈ ball c δ, ‖f ν z - f ν w‖ ≤ X := by
      intro w hw
      have h := hCO0 c δ hδ0 (f ν) hfB z hzc w hw
      have h2 : eLpNorm (fderiv ℝ (f ν)) (ENNReal.ofReal p) (volume.restrict (ball c δ)) ≤ C :=
        (eLpNorm_mono_measure _ (Measure.restrict_mono hBD le_rfl)).trans hC2
      have h3 : ‖f ν z - f ν w‖ₑ ≤ ENNReal.ofReal X := by
        calc ‖f ν z - f ν w‖ₑ ≤ ENNReal.ofReal (CO0 * δ ^ (1 - 2 / p)) *
              eLpNorm (fderiv ℝ (f ν)) (ENNReal.ofReal p) (volume.restrict (ball c δ)) := h
          _ ≤ ENNReal.ofReal (max CO0 0 * δ ^ (1 - 2 / p)) * C :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
                (Real.rpow_nonneg hδ0.le _))) h2
          _ = ENNReal.ofReal X := by
              rw [hX, ENNReal.ofReal_mul (mul_nonneg (le_max_right _ _)
                (Real.rpow_nonneg hδ0.le _)), ENNReal.ofReal_coe_nnreal]
      have hX0 : 0 ≤ X := mul_nonneg (mul_nonneg (le_max_right _ _)
        (Real.rpow_nonneg hδ0.le _)) C.2
      rw [← ofReal_norm_eq_enorm] at h3
      exact (ENNReal.ofReal_le_ofReal_iff hX0).1 h3
    -- integrate over the disc
    have hμ : (volume.restrict (ball c δ)) univ = V := by
      rw [Measure.restrict_apply_univ, hV, Measure.addHaar_ball_center]
    have hμ0 : volume.restrict (ball c δ) ≠ 0 := by
      intro h0
      have := congrArg (fun μ : Measure ℂ => μ univ) h0
      simp only [hμ, Measure.coe_zero, Pi.zero_apply] at this
      exact hV0 this
    have hsplit : (fun _ : ℂ => f ν z) = (fun w => f ν z - f ν w) + f ν := by
      funext w; simp
    have hm1 : AEStronglyMeasurable (fun w => f ν z - f ν w) (volume.restrict (ball c δ)) :=
      (continuousOn_const.sub hcont).aestronglyMeasurable measurableSet_ball
    have hm2 : AEStronglyMeasurable (f ν) (volume.restrict (ball c δ)) :=
      hcont.aestronglyMeasurable measurableSet_ball
    have hq1 : (1 : ℝ≥0∞) ≤ q := by rw [hq]; rw [ENNReal.one_le_ofReal]; linarith
    have hkey := eLpNorm_add_le hm1 hm2 hq1
    rw [← hsplit, eLpNorm_const _ hq0 hμ0, hμ] at hkey
    have hb1 := eLpNorm_le_of_ae_bound (p := q) (μ := volume.restrict (ball c δ))
      (ae_restrict_of_forall_mem measurableSet_ball hosc)
    rw [hμ] at hb1
    have hb2 : eLpNorm (f ν) q (volume.restrict (ball c δ)) ≤ C :=
      (eLpNorm_mono_measure _ (Measure.restrict_mono hBD le_rfl)).trans hC1
    rw [hqt, one_div] at hkey
    rw [hqt] at hb1
    have hfin : ‖f ν z‖ₑ * W ≤ W * ENNReal.ofReal X + C := by
      rw [hW]; exact hkey.trans (add_le_add hb1 hb2)
    -- divide by `W`
    have hfin2 : ‖f ν z‖ₑ ≤ ENNReal.ofReal X + (C : ℝ≥0∞) / W := by
      have h := (ENNReal.le_div_iff_mul_le (Or.inl hW0) (Or.inl hWt)).2 hfin
      rwa [ENNReal.add_div, mul_comm, mul_div_assoc, ENNReal.div_self hW0 hWt, mul_one] at h
    have hX0 : 0 ≤ X := mul_nonneg (mul_nonneg (le_max_right _ _)
      (Real.rpow_nonneg hδ0.le _)) C.2
    have hCW : (C : ℝ≥0∞) / W ≠ ⊤ := ENNReal.div_ne_top ENNReal.coe_ne_top hW0
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_toReal hCW,
      ← ENNReal.ofReal_add hX0 ENNReal.toReal_nonneg] at hfin2
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hX0 ENNReal.toReal_nonneg)).1 hfin2
  -- pass to the boundary by continuity
  refine ⟨M, fun ν hν z hz hzr => ?_⟩
  have hcont : ContinuousWithinAt (f ν) D z := (hf ν hν).continuousOn z hz
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), z + (ε : ℂ) * Complex.I ∈ D ∧
      ‖f ν (z + (ε : ℂ) * Complex.I)‖ ≤ M := by
    filter_upwards [Ioo_mem_nhdsGT hδ0] with ε hε
    have him : (z + (ε : ℂ) * Complex.I).im = z.im + ε := by simp
    have hn : ‖z + (ε : ℂ) * Complex.I‖ ≤ ‖z‖ + ε := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hε.1]
    have h1 : ‖z + (ε : ℂ) * Complex.I‖ < r + δ := by linarith [hε.2]
    refine ⟨⟨by linarith, by rw [him]; linarith [hz.2, hε.1]⟩, ?_⟩
    exact hint ν hν _ h1 (by rw [him]; linarith [hz.2, hε.1])
  have ht : Tendsto (fun ε : ℝ => z + (ε : ℂ) * Complex.I) (𝓝[>] 0) (𝓝[D] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun ε h => h.1⟩
    have hc : Continuous (fun ε : ℝ => z + (ε : ℂ) * Complex.I) := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  have hlim := (continuous_norm.tendsto _).comp (hcont.tendsto.comp ht)
  exact le_of_tendsto hlim (hev.mono fun ε h => h.2)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal

theorem solution {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (p : ℝ) (hp : 2 < p) (ρ : ℝ) (f : ℕ → ℂ → F) (N₀ : ℕ) :
    let D : Set ℂ := {z | ‖z‖ < ρ ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < ρ ∧ 0 < z.im}
    (∀ ν ≥ N₀, ContDiffOn ℝ 1 (f ν) D) →
    (∃ C : ℝ≥0, ∀ ν ≥ N₀, eLpNorm (f ν) (ENNReal.ofReal p) (volume.restrict D₀) ≤ C ∧
      eLpNorm (fderiv ℝ (f ν)) (ENNReal.ofReal p) (volume.restrict D₀) ≤ C) →
    ∀ r < ρ, ∃ M : ℝ, ∀ ν ≥ N₀, ∀ z ∈ D, ‖z‖ ≤ r → ‖f ν z‖ ≤ M :=
  exists_norm_le_halfDisk_of_eLpNorm_fderiv_le_aux p hp ρ f N₀
