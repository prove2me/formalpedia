-- Prove2me | solution 1 for FiniteEnergyPlane.exists_isCompact_mapsTo_near_boundary_point_of_gradNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T10:36:28.102053+00:00
-- url     : https://prove2.me/submissions/c23e4d10-ceb6-4a1f-bf69-a797fe32f267

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_37.hex_c1.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.hex_27.hex_c9.Thm_FiniteEnergyPlane_isCompact_energySurface
import Theorems.hex_67.hex_f9.Thm_FiniteEnergyPlane_aCoord_eq_zero_of_mem_energySurface
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds



set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

theorem gbb1_img (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (z' : ℂ) (hz' : ‖z'‖ = 1) (r : ℝ) (u : ℕ → ℂ → V 1)
    (hu : ∀ k, ContDiffOn ℝ 1 (u k) ((closedBall 0 1 ∩ ball z' r) \ {z'}))
    (hu₀ : ∀ k, ∀ z ∈ (closedBall 0 1 ∩ ball z' r) \ {z'}, u k z ≠ 0)
    (hb : ∀ k, ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball z' r, z ≠ z' → u k z ∈ energySurface H)
    (hgrad : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ (closedBall 0 1 ∩ ball z' r) \ {z'} →
      ∃ M : ℝ, ∀ k, ∀ z ∈ Q ∩ ball (0 : ℂ) 1, gradNorm H (u k) z ≤ M) :
    ∀ Q : Set ℂ, IsCompact Q → Q ⊆ (closedBall 0 1 ∩ ball z' r) \ {z'} →
      ∃ K' : Set (V 1), IsCompact K' ∧ (0 : V 1) ∉ K' ∧ ∀ k, ∀ z ∈ Q, u k z ∈ K' := by
  intro Q hQc hQW
  set W : Set ℂ := (closedBall 0 1 ∩ ball z' r) \ {z'} with hWdef
  rcases Q.eq_empty_or_nonempty with hQe | ⟨q₀, hq₀⟩
  · exact ⟨∅, isCompact_empty, fun h => h, fun k z hz => by simp [hQe] at hz⟩
  have hr : 0 < r := by
    have := (hQW hq₀).1.2
    exact lt_of_le_of_lt dist_nonneg this
  have hz'0 : z' ≠ 0 := by rintro rfl; simp at hz'
  -- the anchor points
  set β : ℝ := min r 1 / 2 with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 / 2 := by
    have : min r 1 ≤ 1 := min_le_right _ _
    linarith
  have hβr : β < r := by
    have : min r 1 ≤ r := min_le_left _ _
    linarith
  set c₀ : ℂ := ((1 - β : ℝ) : ℂ) * z' with hc₀
  have hc₀n : ‖c₀‖ = 1 - β := by
    rw [hc₀, norm_mul, hz', mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hc₀z : ‖c₀ - z'‖ = β := by
    have : c₀ - z' = ((-β : ℝ) : ℂ) * z' := by
      rw [hc₀]; push_cast; ring
    rw [this, norm_mul, hz', mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos hβ0]
  set ζ₀ : ℂ := z' * Complex.exp (Complex.I * (β : ℂ)) with hζ₀
  have hζ₀n : ‖ζ₀‖ = 1 := by
    rw [hζ₀, norm_mul, hz', one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hζ₀z : ‖ζ₀ - z'‖ ≤ β := by
    have : ζ₀ - z' = z' * (Complex.exp (Complex.I * (β : ℂ)) - 1) := by rw [hζ₀]; ring
    rw [this, norm_mul, hz', one_mul, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
    have h1 := Real.sin_le (x := β / 2) (by positivity)
    have h0 : 0 ≤ Real.sin (β / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_gt_three])
    rw [abs_of_nonneg h0]
    linarith
  have hζ₀ne : ζ₀ ≠ z' := by
    intro h
    have h1 : Complex.exp (Complex.I * (β : ℂ)) = 1 := by
      have : z' * Complex.exp (Complex.I * (β : ℂ)) = z' * 1 := by rw [mul_one]; exact h
      exact mul_left_cancel₀ hz'0 this
    have h2 := Complex.norm_exp_I_mul_ofReal_sub_one β
    rw [h1, sub_self, norm_zero, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two] at h2
    have h3 : 0 < Real.sin (β / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_gt_three])
    rw [abs_of_pos h3] at h2
    linarith
  have hζ₀W : ζ₀ ∈ W := ⟨⟨by simp [hζ₀n], by
    rw [mem_ball, dist_eq_norm]; linarith⟩, hζ₀ne⟩
  -- the segments to c₀
  set γ : ℂ → ℝ → ℂ := fun z t => z + (t : ℂ) * (c₀ - z) with hγ
  have hγint : ∀ z ∈ W, ∀ t : ℝ, 0 < t → t ≤ 1 → γ z t ∈ ball (0 : ℂ) 1 ∩ ball z' r := by
    intro z hz t ht0 ht1
    have hzn : ‖z‖ ≤ 1 := by simpa using hz.1.1
    have hzr : ‖z - z'‖ < r := by simpa [dist_eq_norm] using hz.1.2
    have heq : γ z t = ((1 - t : ℝ) : ℂ) * z + (t : ℂ) * c₀ := by
      simp only [hγ]; push_cast; ring
    have heq' : γ z t - z' = ((1 - t : ℝ) : ℂ) * (z - z') + (t : ℂ) * (c₀ - z') := by
      rw [heq]; push_cast; ring
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, heq]
      calc ‖((1 - t : ℝ) : ℂ) * z + (t : ℂ) * c₀‖
          ≤ ‖((1 - t : ℝ) : ℂ) * z‖ + ‖(t : ℂ) * c₀‖ := norm_add_le _ _
        _ = (1 - t) * ‖z‖ + t * (1 - β) := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, hc₀n,
            Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0.le]
        _ < 1 := by nlinarith
    · rw [mem_ball, dist_eq_norm, heq']
      calc ‖((1 - t : ℝ) : ℂ) * (z - z') + (t : ℂ) * (c₀ - z')‖
          ≤ ‖((1 - t : ℝ) : ℂ) * (z - z')‖ + ‖(t : ℂ) * (c₀ - z')‖ := norm_add_le _ _
        _ = (1 - t) * ‖z - z'‖ + t * β := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, hc₀z,
            Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0.le]
        _ < r := by nlinarith
  have hγW : ∀ z ∈ W, ∀ t ∈ Icc (0 : ℝ) 1, γ z t ∈ W := by
    intro z hz t ht
    rcases ht.1.lt_or_eq with ht0 | ht0
    · have h := hγint z hz t ht0 ht.2
      refine ⟨⟨ball_subset_closedBall h.1, h.2⟩, fun he => ?_⟩
      have h1 : ‖γ z t‖ < 1 := by simpa using h.1
      rw [mem_singleton_iff.1 he, hz'] at h1
      exact lt_irrefl _ h1
    · simpa [hγ, ← ht0] using hz
  -- the compact set swept by the segments
  set C : Set ℂ := (fun p : ℂ × ℝ => γ p.1 p.2) '' ((Q ∪ {ζ₀}) ×ˢ Icc (0 : ℝ) 1) with hC
  have hCc : IsCompact C :=
    ((hQc.union isCompact_singleton).prod isCompact_Icc).image (by simp only [hγ]; fun_prop)
  have hQζW : Q ∪ {ζ₀} ⊆ W := union_subset hQW (singleton_subset_iff.2 hζ₀W)
  have hCW : C ⊆ W := by
    rintro _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
    exact hγW z (hQζW hz) t ht
  obtain ⟨M₀, hM₀⟩ := hgrad C hCc hCW
  set M : ℝ := max M₀ 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have hWo : IsOpen (ball (0 : ℂ) 1 ∩ ball z' r) := isOpen_ball.inter isOpen_ball
  have hWo' : ball (0 : ℂ) 1 ∩ ball z' r ⊆ W := by
    intro w hw
    refine ⟨⟨ball_subset_closedBall hw.1, hw.2⟩, fun he => ?_⟩
    have h1 : ‖w‖ < 1 := by simpa using hw.1
    rw [mem_singleton_iff.1 he, hz'] at h1
    exact lt_irrefl _ h1
  -- the a-coordinate along a segment
  have hseg : ∀ k, ∀ z ∈ Q ∪ {ζ₀},
      |aCoord H (u k z) - aCoord H (u k c₀)| ≤ M * ‖c₀ - z‖ := by
    intro k z hzQ
    have hz := hQζW hzQ
    let h : ℝ → ℝ := fun t => aCoord H (u k (γ z t))
    have hγd : ∀ t, HasDerivAt (γ z) (c₀ - z) t := by
      intro t
      have := ((hasDerivAt_id t).ofReal_comp.mul_const (c₀ - z)).const_add z
      simpa [hγ] using this
    have hcont : ContinuousOn h (Icc 0 1) := by
      intro t ht
      have hvc : ContinuousWithinAt (u k) W (γ z t) := (hu k).continuousOn _ (hγW z hz t ht)
      have hac : ContinuousAt (aCoord H) (u k (γ z t)) :=
        (contDiffAt_aCoord_proj H hH _ (hu₀ k _ (hγW z hz t ht))).1.continuousAt
      have hvγ : ContinuousWithinAt (fun s => u k (γ z s)) (Icc 0 1) t :=
        hvc.comp (hγd t).continuousAt.continuousWithinAt fun s hs => hγW z hz s hs
      exact ContinuousAt.comp_continuousWithinAt (f := fun s => u k (γ z s)) (x := t) hac hvγ
    have hderiv : ∀ t, 0 < t → t ≤ 1 → HasDerivAt h
        (fderiv ℝ (fun w => aCoord H (u k w)) (γ z t) (c₀ - z)) t := by
      intro t ht0 ht1
      have hmem := hγint z hz t ht0 ht1
      have hvd : DifferentiableAt ℝ (u k) (γ z t) :=
        ((hu k).differentiableOn (by simp) _ (hWo' hmem)).differentiableAt
          (Filter.mem_of_superset (hWo.mem_nhds hmem) hWo')
      have had : DifferentiableAt ℝ (aCoord H) (u k (γ z t)) :=
        (contDiffAt_aCoord_proj H hH _ (hu₀ k _ (hWo' hmem))).1.differentiableAt (by simp)
      exact (had.comp _ hvd).hasFDerivAt.comp_hasDerivAt t (hγd t)
    have hbound : ∀ t, 0 < t → t ≤ 1 →
        ‖fderiv ℝ (fun w => aCoord H (u k w)) (γ z t) (c₀ - z)‖ ≤ M * ‖c₀ - z‖ := by
      intro t ht0 ht1
      have hmem := hγint z hz t ht0 ht1
      have hg := hM₀ k (γ z t) ⟨⟨⟨z, t⟩, ⟨hzQ, ht0.le, ht1⟩, rfl⟩, hmem.1⟩
      have hle : ‖fderiv ℝ (fun w => aCoord H (u k w)) (γ z t)‖ ≤ M := by
        refine le_trans ?_ (hg.trans (le_max_left _ _))
        unfold gradNorm
        exact le_add_of_nonneg_right (norm_nonneg _)
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
    have hmv : ∀ ε ∈ Ioo (0 : ℝ) 1, |h 1 - h ε| ≤ M * ‖c₀ - z‖ := by
      intro ε hε
      have := norm_image_sub_le_of_norm_deriv_le_segment' (a := ε) (b := 1) (f := h)
        (f' := fun t => fderiv ℝ (fun w => aCoord H (u k w)) (γ z t) (c₀ - z))
        (C := M * ‖c₀ - z‖)
        (fun t ht => (hderiv t (lt_of_lt_of_le hε.1 ht.1) ht.2).hasDerivWithinAt)
        (fun t ht => hbound t (lt_of_lt_of_le hε.1 ht.1) ht.2.le) 1 ⟨hε.2.le, le_rfl⟩
      rw [Real.norm_eq_abs] at this
      have h3 : M * ‖c₀ - z‖ * (1 - ε) ≤ M * ‖c₀ - z‖ := by
        have : 0 ≤ M * ‖c₀ - z‖ := mul_nonneg hM0 (norm_nonneg _)
        nlinarith [hε.1]
      linarith
    have hlim : Tendsto (fun ε => |h 1 - h ε|) (𝓝[>] 0) (𝓝 (|h 1 - h 0|)) := by
      have hc : ContinuousWithinAt h (Ioo 0 1) 0 :=
        (hcont 0 ⟨le_rfl, zero_le_one⟩).mono Ioo_subset_Icc_self
      rw [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT one_pos] at hc
      exact (tendsto_const_nhds.sub hc).abs
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |h 1 - h ε| ≤ M * ‖c₀ - z‖ := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε using hmv ε hε
    have hfin := le_of_tendsto hlim hev
    have hγ0 : γ z 0 = z := by simp [hγ]
    have hγ1 : γ z 1 = c₀ := by simp [hγ]
    rw [abs_sub_comm]
    simpa [h, hγ0, hγ1] using hfin
  -- the bound on the a-coordinate
  have hζ₀0 : ∀ k, aCoord H (u k ζ₀) = 0 := fun k =>
    aCoord_eq_zero_of_mem_energySurface H hH _
      (hb k ζ₀ ⟨by simp [hζ₀n], hζ₀W.1.2⟩ hζ₀ne)
  have hnorm2 : ∀ z ∈ W, ‖c₀ - z‖ ≤ 2 := by
    intro z hz
    have hzn : ‖z‖ ≤ 1 := by simpa using hz.1.1
    calc ‖c₀ - z‖ ≤ ‖c₀‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [hc₀n]; linarith
  have hA : ∀ k, ∀ z ∈ Q, |aCoord H (u k z)| ≤ 4 * M := by
    intro k z hz
    have h1 := hseg k z (Or.inl hz)
    have h2 := hseg k ζ₀ (Or.inr rfl)
    rw [hζ₀0, zero_sub, abs_neg] at h2
    have h3 := hnorm2 z (hQW hz)
    have h4 := hnorm2 ζ₀ hζ₀W
    have h5 : |aCoord H (u k z)| ≤ |aCoord H (u k z) - aCoord H (u k c₀)| +
        |aCoord H (u k c₀)| := by
      have := abs_sub_abs_le_abs_sub (aCoord H (u k z)) (aCoord H (u k c₀))
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h3 hM0, mul_le_mul_of_nonneg_left h4 hM0]
  -- the compact set of values
  have hdec : ∀ y : V 1, y ≠ 0 →
      H (proj H y) = 1 ∧ y = Real.exp (2 * aCoord H y) • proj H y := by
    intro y hy
    obtain ⟨r, ⟨hr0, hr1⟩, -⟩ := hH.2.1 y hy
    have e1 : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := ⟨r, hr0, hr1⟩
    have hs : scaleToS H y = Classical.choose e1 := by unfold scaleToS; rw [dif_pos e1]
    obtain ⟨hs0, hs1⟩ := Classical.choose_spec e1
    refine ⟨by unfold proj; rw [hs]; exact hs1, ?_⟩
    unfold proj aCoord
    rw [hs, smul_smul]
    have : Real.exp (2 * (-Real.log (Classical.choose e1) / 2)) = (Classical.choose e1)⁻¹ := by
      rw [show 2 * (-Real.log (Classical.choose e1) / 2) = -Real.log (Classical.choose e1) by ring,
        Real.exp_neg, Real.exp_log hs0]
    rw [this, inv_mul_cancel₀ hs0.ne', one_smul]
  set S := energySurface H
  have hS : IsCompact S := isCompact_energySurface H hH
  refine ⟨(fun p : ℝ × V 1 => Real.exp (2 * p.1) • p.2) '' (Icc (-(4 * M)) (4 * M) ×ˢ S),
    (isCompact_Icc.prod hS).image (by fun_prop), ?_, ?_⟩
  · rintro ⟨⟨a, x⟩, ⟨-, hx⟩, h0⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      have := hH.2.2 0 hx
      simp at this
    exact smul_ne_zero (Real.exp_pos _).ne' hx0 h0
  · intro k z hz
    obtain ⟨h1, h2⟩ := hdec _ (hu₀ k z (hQW hz))
    exact ⟨(aCoord H (u k z), proj H (u k z)), ⟨abs_le.1 (hA k z hz), h1⟩, h2.symm⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (z' : ℂ) (hz' : ‖z'‖ = 1) (r : ℝ) (u : ℕ → ℂ → V 1)
    (hu : ∀ k, ContDiffOn ℝ 1 (u k) ((closedBall 0 1 ∩ ball z' r) \ {z'}))
    (hu₀ : ∀ k, ∀ z ∈ (closedBall 0 1 ∩ ball z' r) \ {z'}, u k z ≠ 0)
    (hb : ∀ k, ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball z' r, z ≠ z' → u k z ∈ energySurface H)
    (hgrad : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ (closedBall 0 1 ∩ ball z' r) \ {z'} →
      ∃ M : ℝ, ∀ k, ∀ z ∈ Q ∩ ball (0 : ℂ) 1, gradNorm H (u k) z ≤ M) :
    ∀ Q : Set ℂ, IsCompact Q → Q ⊆ (closedBall 0 1 ∩ ball z' r) \ {z'} →
      ∃ K' : Set (V 1), IsCompact K' ∧ (0 : V 1) ∉ K' ∧ ∀ k, ∀ z ∈ Q, u k z ∈ K' :=
  gbb1_img H hH z' hz' r u hu hu₀ hb hgrad
