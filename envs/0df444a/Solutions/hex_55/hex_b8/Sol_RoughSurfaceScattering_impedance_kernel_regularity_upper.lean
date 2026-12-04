-- Prove2me | solution 1 for RoughSurfaceScattering.impedance_kernel_regularity_upper
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T16:28:15.574793+00:00
-- url     : https://prove2.me/submissions/d6136df0-e1b8-4706-9284-9e3fd3177a16
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_ce.hex_12.Thm_RoughSurfaceScattering_Gimp_contDiffAt_offdiag

open MeasureTheory
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (a : ℝ) (ha : a < finf f) (z : R2) (hz : z ∈ Dplus f) :
    (∀ t : ℝ, DifferentiableAt ℝ (fun z' => Gimp k a 1 z' (gpt f t)) z ∧
      DifferentiableAt ℝ (fun z' => fderiv ℝ (fun y => Gimp k a 1 z' y) (gpt f t) (normalUp f t)) z) ∧
    Continuous (fun t => Gimp k a 1 z (gpt f t)) ∧
    Continuous (fun t => fderiv ℝ (fun y => Gimp k a 1 z y) (gpt f t) (normalUp f t)) ∧
    Continuous (fun t => fderiv ℝ (fun z' => Gimp k a 1 z' (gpt f t)) z) ∧
    Continuous (fun t => fderiv ℝ (fun z' => fderiv ℝ (fun y => Gimp k a 1 z' y) (gpt f t)
      (normalUp f t)) z) := by
  obtain ⟨hdf, hcd, ⟨Cf, hCf⟩, -, -⟩ := hf
  set J : R2 × R2 → ℂ := fun p => Gimp k a 1 p.1 p.2 with hJ
  have hbdd : BddBelow (Set.range f) := ⟨-Cf, by
    rintro _ ⟨t, rfl⟩; have := hCf t; rw [abs_le] at this; linarith⟩
  have hfa : ∀ t, a < f t := fun t => lt_of_lt_of_le ha (ciInf_le hbdd t)
  have hg1 : ∀ t, (gpt f t) 1 = f t := fun t => by simp [gpt, pt]
  have hg0 : ∀ t, (gpt f t) 0 = t := fun t => by simp [gpt, pt]
  have hza : a < z 1 := lt_trans (hfa (z 0)) hz
  have hne : ∀ t, z ≠ gpt f t := by
    intro t h
    have h0 : z 0 = t := by rw [h, hg0]
    have h1 : z 1 = f t := by rw [h, hg1]
    have : f (z 0) < z 1 := hz
    rw [h0, h1] at this; exact lt_irrefl _ this
  have hJc : ∀ t, ContDiffAt ℝ 2 J (z, gpt f t) := fun t =>
    Gimp_contDiffAt_offdiag k hk a z (gpt f t) (hne t) hza (by rw [hg1]; exact hfa t)
  have hfc : Continuous f := hdf.continuous
  have hgc : Continuous (gpt f) := by unfold gpt pt; fun_prop
  have hf1 : ContDiff ℝ 1 f := contDiff_one_iff_deriv.2 ⟨hdf, hcd⟩
  have hg1c : ContDiff ℝ 1 (gpt f) := by
    unfold gpt pt
    have e : (fun s => !₂[s, f s]) = fun s => (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm ![s, f s] := rfl
    rw [e]
    refine (LinearEquiv.toContinuousLinearEquiv
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm).contDiff.comp ?_
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · simp; fun_prop
    · simpa using hf1
  have hnc : Continuous (normalUp f) := by
    unfold normalUp normal arcDen pt
    have hpos : ∀ s, Real.sqrt (1 + deriv f s ^ 2) ≠ 0 := fun s =>
      (Real.sqrt_pos.2 (by positivity)).ne'
    have : Continuous fun s => (Real.sqrt (1 + deriv f s ^ 2))⁻¹ :=
      (by fun_prop : Continuous fun s => Real.sqrt (1 + deriv f s ^ 2)).inv₀ hpos
    fun_prop
  -- joint C¹ smoothness of the partial derivative `P(z', y) = ∂_y G(z', y)`
  have hP : ∀ t, ContDiffAt ℝ 1 (fun q : R2 × R2 => fderiv ℝ (fun y => J (q.1, y)) q.2)
      (z, gpt f t) := by
    intro t
    refine ContDiffAt.fderiv (n := 2) (f := fun (q : R2 × R2) y => J (q.1, y)) (g := Prod.snd) ?_
      contDiffAt_snd (by norm_num)
    have : (Function.uncurry fun (q : R2 × R2) y => J (q.1, y)) =
        J ∘ (fun p : (R2 × R2) × R2 => (p.1.1, p.2)) := rfl
    rw [this]
    exact (hJc t).comp ((z, gpt f t), gpt f t) (f := fun p : (R2 × R2) × R2 => (p.1.1, p.2)) (by fun_prop)
  refine ⟨fun t => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have := (hJc t).comp z (f := fun z' => (z', gpt f t)) (by fun_prop)
    exact this.differentiableAt (by norm_num)
  · have h1 : ContDiffAt ℝ 1 (fun z' => fderiv ℝ (fun y => J (z', y)) (gpt f t)) z :=
      (hP t).comp z (f := fun z' => (z', gpt f t)) (by fun_prop)
    exact (h1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)
  · refine continuous_iff_continuousAt.2 fun t => ?_
    exact ((hJc t).continuousAt).comp (f := fun s => (z, gpt f s)) (by fun_prop)
  · refine Continuous.clm_apply ?_ hnc
    refine continuous_iff_continuousAt.2 fun t => ?_
    have := (hP t).continuousAt.comp (f := fun s => (z, gpt f s)) (x := t) (by fun_prop)
    exact this
  · refine continuous_iff_continuousAt.2 fun t => ?_
    have h : ContDiffAt ℝ 0 (fun s => fderiv ℝ (fun z' => J (z', gpt f s)) ((fun _ => z) s)) t := by
      refine ContDiffAt.fderiv (n := 1) (f := fun s z' => J (z', gpt f s)) (g := fun _ => z) ?_
        contDiffAt_const (by norm_num)
      have : (Function.uncurry fun s z' => J (z', gpt f s)) =
          J ∘ (fun p : ℝ × R2 => (p.2, gpt f p.1)) := rfl
      rw [this]
      refine ((hJc t).of_le (by norm_num)).comp (t, z) ?_
      exact contDiffAt_snd.prodMk ((hg1c.contDiffAt).comp _ contDiffAt_fst)
    exact h.continuousAt
  · have key : ∀ t, fderiv ℝ (fun z' => fderiv ℝ (fun y => Gimp k a 1 z' y) (gpt f t)
        (normalUp f t)) z =
        (fderiv ℝ (fun z' => fderiv ℝ (fun y => J (z', y)) (gpt f t)) z).flip (normalUp f t) := by
      intro t
      have hd : DifferentiableAt ℝ (fun z' => fderiv ℝ (fun y => J (z', y)) (gpt f t)) z :=
        (((hP t).comp z (f := fun z' => (z', gpt f t)) (by fun_prop))).differentiableAt
          (by norm_num)
      have := fderiv_clm_apply hd (differentiableAt_const (normalUp f t))
      simpa using this
    simp_rw [key]
    have hM : Continuous fun t => fderiv ℝ (fun z' => fderiv ℝ (fun y => J (z', y)) (gpt f t)) z := by
      refine continuous_iff_continuousAt.2 fun t => ?_
      have h : ContDiffAt ℝ 0 (fun s => fderiv ℝ
          (fun z' => fderiv ℝ (fun y => J (z', y)) (gpt f s)) ((fun _ => z) s)) t := by
        refine ContDiffAt.fderiv (n := 1) (f := fun s z' => fderiv ℝ (fun y => J (z', y)) (gpt f s))
          (g := fun _ => z) ?_ contDiffAt_const (by norm_num)
        have : (Function.uncurry fun s z' => fderiv ℝ (fun y => J (z', y)) (gpt f s)) =
            (fun q : R2 × R2 => fderiv ℝ (fun y => J (q.1, y)) q.2) ∘
              (fun p : ℝ × R2 => (p.2, gpt f p.1)) := rfl
        rw [this]
        refine (hP t).comp (t, z) ?_
        exact contDiffAt_snd.prodMk ((hg1c.contDiffAt).comp _ contDiffAt_fst)
      exact h.continuousAt
    have hfl : Continuous fun t =>
        (ContinuousLinearMap.flipₗᵢ ℝ R2 R2 ℂ
          (fderiv ℝ (fun z' => fderiv ℝ (fun y => J (z', y)) (gpt f t)) z)) (normalUp f t) :=
      ((ContinuousLinearMap.flipₗᵢ ℝ R2 R2 ℂ).continuous.comp hM).clm_apply hnc
    exact hfl
