-- Prove2me | solution 1 for RoughSurfaceScattering.Gimp_line_curve_decay
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T04:50:53.785779+00:00
-- url     : https://prove2.me/submissions/97195d4f-b321-4bd4-b6aa-16b52c2de58c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_f8.hex_c5.Thm_RoughSurfaceScattering_Gimp_offdiag_decay
import Theorems.hex_ce.hex_12.Thm_RoughSurfaceScattering_Gimp_contDiffAt_offdiag

open MeasureTheory Filter Topology
open RoughSurfaceScattering

namespace LCDF

lemma coord_le (z : R2) (i : Fin 2) : |z i| ≤ ‖z‖ := by
  have := PiLp.norm_apply_le z i
  simpa [Real.norm_eq_abs] using this

lemma normalUp_norm (f : ℝ → ℝ) (s : ℝ) : ‖normalUp f s‖ = 1 := by
  have hpos : 0 < arcDen f s := Real.sqrt_pos.mpr (by positivity)
  have hpt : ‖pt (deriv f s) (-1)‖ = arcDen f s := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [pt, arcDen]
    ring_nf
  rw [normalUp, norm_neg, normal, norm_smul, hpt, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
    inv_mul_cancel₀ hpos.ne']

/-- partial derivative in the second variable equals the full derivative composed with `inr`. -/
lemma fderiv_snd (F : R2 × R2 → ℂ) (x y : R2) (hF : DifferentiableAt ℝ F (x, y)) :
    fderiv ℝ (fun y' => F (x, y')) y = (fderiv ℝ F (x, y)).comp (ContinuousLinearMap.inr ℝ R2 R2) := by
  have hg : HasFDerivAt (fun y' : R2 => (x, y')) (ContinuousLinearMap.inr ℝ R2 R2) y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  exact (hF.hasFDerivAt.comp y hg).fderiv

end LCDF

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (a : ℝ) (ha : a < finf f) (h : ℝ) (hh : fsup f < h) :
    Continuous (fun p : ℝ × ℝ => Gimp k a 1 (pt p.2 h) (gpt f p.1)) ∧
    Continuous (fun p : ℝ × ℝ =>
      fderiv ℝ (fun y => Gimp k a 1 (pt p.2 h) y) (gpt f p.1) (normalUp f p.1)) ∧
    ∃ C : ℝ, ∀ t s : ℝ,
      ‖Gimp k a 1 (pt t h) (gpt f s)‖ ≤ C * (1 + |t - s|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun y => Gimp k a 1 (pt t h) y) (gpt f s) (normalUp f s)‖ ≤
        C * (1 + |t - s|) ^ (-(3 / 2 : ℝ)) := by
  have hfc : Continuous f := hf.1.continuous
  have hdc : Continuous (deriv f) := hf.2.1
  obtain ⟨-, -, ⟨Cf, hCf⟩, -, -⟩ := hf
  have fge : ∀ s, finf f ≤ f s := fun s =>
    ciInf_le ⟨-Cf, by rintro _ ⟨s, rfl⟩; have := hCf s; rw [abs_le] at this; linarith⟩ s
  have fle : ∀ s, f s ≤ fsup f := fun s =>
    le_ciSup ⟨Cf, by rintro _ ⟨s, rfl⟩; have := hCf s; rw [abs_le] at this; linarith⟩ s
  set F : R2 × R2 → ℂ := fun p => Gimp k a 1 p.1 p.2 with hFdef
  have hX : Continuous (fun p : ℝ × ℝ => (pt p.2 h : R2)) := by
    unfold pt; fun_prop
  have hY : Continuous (fun p : ℝ × ℝ => gpt f p.1) := by
    unfold gpt pt; fun_prop
  have hXY : Continuous (fun p : ℝ × ℝ => ((pt p.2 h : R2), gpt f p.1)) := hX.prodMk hY
  have hX1 : ∀ p : ℝ × ℝ, (pt p.2 h : R2) 1 = h := fun p => by simp [pt]
  have hX0 : ∀ p : ℝ × ℝ, (pt p.2 h : R2) 0 = p.2 := fun p => by simp [pt]
  have hY1 : ∀ s, (gpt f s) 1 = f s := fun s => by simp [gpt, pt]
  have hY0 : ∀ s, (gpt f s) 0 = s := fun s => by simp [gpt, pt]
  have hsep : ∀ t s, h - fsup f ≤ ‖(pt t h : R2) - gpt f s‖ := by
    intro t s
    have := LCDF.coord_le ((pt t h : R2) - gpt f s) 1
    simp only [PiLp.sub_apply] at this
    rw [hX1 (s, t), hY1] at this
    have := fle s
    have : h - f s ≤ |h - f s| := le_abs_self _
    linarith
  have hne : ∀ t s, (pt t h : R2) ≠ gpt f s := by
    intro t s e
    have := hsep t s
    rw [e, sub_self, norm_zero] at this
    linarith
  have hCD : ∀ p : ℝ × ℝ, ContDiffAt ℝ 2 F ((pt p.2 h : R2), gpt f p.1) := by
    intro p
    exact Gimp_contDiffAt_offdiag k hk a _ _ (hne p.2 p.1)
      (by rw [hX1]; linarith [fle 0, fge 0]) (by rw [hY1]; linarith [fge p.1])
  refine ⟨?_, ?_, ?_⟩
  · refine continuous_iff_continuousAt.2 (fun p => ?_)
    exact ((hCD p).continuousAt).comp (f := fun q : ℝ × ℝ => ((pt q.2 h : R2), gpt f q.1))
      hXY.continuousAt
  · -- continuity of the normal derivative
    have hN : Continuous (fun s => normalUp f s) := by
      unfold normalUp normal arcDen pt
      have : ∀ s, (Real.sqrt (1 + deriv f s ^ 2)) ≠ 0 := fun s =>
        (Real.sqrt_pos.mpr (by positivity)).ne'
      fun_prop (disch := exact this _)
    have e : (fun p : ℝ × ℝ =>
        fderiv ℝ (fun y => Gimp k a 1 (pt p.2 h) y) (gpt f p.1) (normalUp f p.1)) =
        fun p => (fderiv ℝ F ((pt p.2 h : R2), gpt f p.1))
          (ContinuousLinearMap.inr ℝ R2 R2 (normalUp f p.1)) := by
      funext p
      have hd : DifferentiableAt ℝ F ((pt p.2 h : R2), gpt f p.1) :=
        (hCD p).differentiableAt (by norm_num)
      exact congrArg (fun L : R2 →L[ℝ] ℂ => L (normalUp f p.1)) (LCDF.fderiv_snd F _ _ hd)
    rw [e]
    refine continuous_iff_continuousAt.2 (fun p => ?_)
    have hfd : ContinuousAt (fderiv ℝ F) ((pt p.2 h : R2), gpt f p.1) :=
      ((hCD p).fderiv_right (m := 1) (by norm_num)).continuousAt
    have h1 : ContinuousAt (fun q : ℝ × ℝ => fderiv ℝ F ((pt q.2 h : R2), gpt f q.1)) p :=
      hfd.comp (f := fun q : ℝ × ℝ => ((pt q.2 h : R2), gpt f q.1)) hXY.continuousAt
    have h2 : ContinuousAt (fun q : ℝ × ℝ => ContinuousLinearMap.inr ℝ R2 R2 (normalUp f q.1)) p :=
      ((ContinuousLinearMap.inr ℝ R2 R2).continuous.comp (hN.comp continuous_fst)).continuousAt
    exact h1.clm_apply h2
  · obtain ⟨C, hC⟩ := Gimp_offdiag_decay k hk a h (h - fsup f) (by linarith)
    refine ⟨C, fun t s => ?_⟩
    have hxa : a < (pt t h : R2) 1 := by rw [hX1 (s, t)]; linarith [fle 0, fge 0]
    have hya : a < (gpt f s) 1 := by rw [hY1]; linarith [fge s]
    have hyB : (gpt f s) 1 ≤ h := by rw [hY1]; linarith [fle s]
    obtain ⟨b1, -, -, b4, -, -⟩ := hC _ _ hxa (by rw [hX1 (s, t)]) hya hyB (hsep t s)
      (normalUp f s) (LCDF.normalUp_norm f s).le
    rw [hX0 (s, t), hY0] at b1 b4
    exact ⟨b1, b4⟩
