-- Prove2me | solution 1 for RoughSurfaceScattering.Pimp_impedance_combination_decay
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T04:38:23.526876+00:00
-- url     : https://prove2.me/submissions/e447320f-8ad8-4a15-abeb-d64e2704d3e9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_09.hex_8a.Thm_RoughSurfaceScattering_Phi_far_field_remainder
import Theorems.hex_40.hex_eb.Thm_RoughSurfaceScattering_Pimp_far_field_remainder

open MeasureTheory Filter Topology
open RoughSurfaceScattering


namespace PIC2

variable {g h : R2 → ℂ}

lemma ev_d {z : R2} (hg : ContDiffAt ℝ 4 g z) (hh : ContDiffAt ℝ 4 h z) :
    ∀ᶠ y in 𝓝 z, fderiv ℝ (fun x => g x + h x) y = fderiv ℝ g y + fderiv ℝ h y := by
  filter_upwards [hg.eventually (by simp), hh.eventually (by simp)] with y hgy hhy
  exact fderiv_add (hgy.differentiableAt (by norm_num)) (hhy.differentiableAt (by norm_num))

lemma d2 {z : R2} (hg : ContDiffAt ℝ 4 g z) (hh : ContDiffAt ℝ 4 h z) :
    fderiv ℝ (fderiv ℝ (fun x => g x + h x)) z = fderiv ℝ (fderiv ℝ g) z + fderiv ℝ (fderiv ℝ h) z := by
  have hev : fderiv ℝ (fun x => g x + h x) =ᶠ[𝓝 z] fun y => fderiv ℝ g y + fderiv ℝ h y :=
    ev_d hg hh
  rw [hev.fderiv_eq]
  exact fderiv_add ((hg.fderiv_right (m := 3) (by norm_num)).differentiableAt (by norm_num))
    ((hh.fderiv_right (m := 3) (by norm_num)).differentiableAt (by norm_num))

lemma d2u {z : R2} (hg : ContDiffAt ℝ 4 g z) (hh : ContDiffAt ℝ 4 h z) (u : R2) :
    fderiv ℝ (fun z' => fderiv ℝ (fun x => g x + h x) z' u) z =
      fderiv ℝ (fun z' => fderiv ℝ g z' u) z + fderiv ℝ (fun z' => fderiv ℝ h z' u) z := by
  have hev : (fun z' => fderiv ℝ (fun x => g x + h x) z' u) =ᶠ[𝓝 z]
      fun z' => fderiv ℝ g z' u + fderiv ℝ h z' u := by
    filter_upwards [ev_d hg hh] with y hy
    rw [hy]; rfl
  rw [hev.fderiv_eq]
  exact fderiv_add (((hg.fderiv_right (m := 3) (by norm_num)).clm_apply
      (contDiffAt_const (c := u))).differentiableAt (by norm_num))
    (((hh.fderiv_right (m := 3) (by norm_num)).clm_apply
      (contDiffAt_const (c := u))).differentiableAt (by norm_num))

lemma d3u {z : R2} (hg : ContDiffAt ℝ 4 g z) (hh : ContDiffAt ℝ 4 h z) (u : R2) :
    fderiv ℝ (fun z'' => fderiv ℝ (fun z' => fderiv ℝ (fun x => g x + h x) z' u) z'') z =
      fderiv ℝ (fun z'' => fderiv ℝ (fun z' => fderiv ℝ g z' u) z'') z +
        fderiv ℝ (fun z'' => fderiv ℝ (fun z' => fderiv ℝ h z' u) z'') z := by
  have hev : (fun z'' => fderiv ℝ (fun z' => fderiv ℝ (fun x => g x + h x) z' u) z'') =ᶠ[𝓝 z]
      fun z'' => fderiv ℝ (fun z' => fderiv ℝ g z' u) z'' +
        fderiv ℝ (fun z' => fderiv ℝ h z' u) z'' := by
    filter_upwards [hg.eventually (by simp), hh.eventually (by simp)] with y hgy hhy
    exact d2u hgy hhy u
  rw [hev.fderiv_eq]
  exact fderiv_add ((((hg.fderiv_right (m := 3) (by norm_num)).clm_apply
      (contDiffAt_const (c := u))).fderiv_right (m := 2) (by norm_num)).differentiableAt
      (by norm_num))
    ((((hh.fderiv_right (m := 3) (by norm_num)).clm_apply
      (contDiffAt_const (c := u))).fderiv_right (m := 2) (by norm_num)).differentiableAt
      (by norm_num))

end PIC2

open PIC2 in
theorem solution (k : ℝ) (hk : 0 < k) (M : ℝ) :
    ∃ R C : ℝ, ∀ z : R2, R ≤ |z 0| → 0 < z 1 → z 1 ≤ M → ∀ u : R2, ‖u‖ ≤ 1 →
      ‖2 * Phi k z 0 + Pimp k 1 z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z => 2 * Phi k z 0 + Pimp k 1 z) z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z' => fderiv ℝ (fun z => 2 * Phi k z 0 + Pimp k 1 z) z') z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z' => fderiv ℝ (fun z => 2 * Phi k z 0 + Pimp k 1 z) z' u) z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z'' => fderiv ℝ (fun z' => fderiv ℝ (fun z => 2 * Phi k z 0 + Pimp k 1 z) z' u)
          z'') z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨R1, C1, hA⟩ := Phi_far_field_remainder k hk
  obtain ⟨Rb, C2, hB⟩ := Pimp_far_field_remainder k hk M
  refine ⟨max R1 Rb, C1 + C2, fun z hz hz1 hzM u hu => ?_⟩
  obtain ⟨cA, a0, a1, a2, a3, a4⟩ := hA z ((le_max_left _ _).trans hz) u hu
  obtain ⟨cB, b0, b1, b2, b3, b4⟩ := hB z ((le_max_right _ _).trans hz) hz1 hzM u hu
  set E : R2 → ℂ := fun z => (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
    Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) with hE
  have hfun : (fun z => 2 * Phi k z 0 + Pimp k 1 z) =
      fun x => (2 * Phi k x 0 - E x) + (Pimp k 1 x + E x) := by
    funext x; ring
  rw [hfun]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc ‖2 * Phi k z 0 + Pimp k 1 z‖ = ‖(2 * Phi k z 0 - E z) + (Pimp k 1 z + E z)‖ := by
          congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  · exact (congrArg norm (fderiv_add (cA.differentiableAt (by norm_num))
      (cB.differentiableAt (by norm_num)))).trans_le
      ((ContinuousLinearMap.opNorm_add_le _ _).trans (by linarith))
  · rw [d2 cA cB]
    exact (ContinuousLinearMap.opNorm_add_le _ _).trans (by linarith)
  · rw [d2u cA cB u]
    exact (ContinuousLinearMap.opNorm_add_le _ _).trans (by linarith)
  · rw [d3u cA cB u]
    exact (ContinuousLinearMap.opNorm_add_le _ _).trans (by linarith)
