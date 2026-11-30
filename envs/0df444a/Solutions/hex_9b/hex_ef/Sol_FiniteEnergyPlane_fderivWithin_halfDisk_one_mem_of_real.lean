-- Prove2me | solution 1 for FiniteEnergyPlane.fderivWithin_halfDisk_one_mem_of_real
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-30T10:59:28.214124+00:00
-- url     : https://prove2.me/submissions/7f1e6bd9-47fa-447e-9474-969cde42e674

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope



namespace FiniteEnergyPlane

open Filter Topology

theorem fderivWithin_halfDisk_one_mem_of_real_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : Submodule ℝ E) (hLc : IsClosed (L : Set E)) (u : ℂ → E)
    (hu : DifferentiableOn ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im})
    (hbdry : ∀ z : ℂ, ‖z‖ < 1 → z.im = 0 → u z ∈ L) (z : ℂ) (hz : ‖z‖ < 1) (hz0 : z.im = 0) :
    fderivWithin ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} z 1 ∈ L := by
  set D : Set ℂ := {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} with hD
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = (x : ℂ) :=
    ⟨z.re, Complex.ext (by simp) (by simp [hz0])⟩
  have hzD : ((x : ℂ)) ∈ D := ⟨hz, by simp⟩
  have hd := (hu _ hzD).hasFDerivWithinAt
  have hx : |x| < 1 := by simpa [Complex.norm_real] using hz
  have hnhds : {t : ℝ | |t| < 1} ∈ 𝓝 x :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds hx
  have hmaps : Set.MapsTo (fun t : ℝ => (t : ℂ)) {t : ℝ | |t| < 1} D := fun t ht =>
    ⟨by simpa [Complex.norm_real] using ht, by simp⟩
  have hc : HasFDerivWithinAt (fun t : ℝ => u (t : ℂ))
      ((fderivWithin ℝ u D (x : ℂ)).comp Complex.ofRealCLM) {t : ℝ | |t| < 1} x :=
    hd.comp x Complex.ofRealCLM.hasFDerivWithinAt hmaps
  have hder : HasDerivAt (fun t : ℝ => u (t : ℂ)) (fderivWithin ℝ u D (x : ℂ) 1) x := by
    have := (hc.hasFDerivAt hnhds).hasDerivAt
    simpa using this
  have hsl := hasDerivAt_iff_tendsto_slope.1 hder
  refine hLc.mem_of_tendsto hsl ?_
  have hev : ∀ᶠ t in 𝓝[≠] x, |t| < 1 := nhdsWithin_le_nhds hnhds
  filter_upwards [hev] with t ht
  rw [slope_def_module]
  refine L.smul_mem _ (L.sub_mem ?_ ?_)
  · exact hbdry _ (by simpa [Complex.norm_real] using ht) (by simp)
  · exact hbdry _ hz (by simp)

end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : Submodule ℝ E) (hLc : IsClosed (L : Set E)) (u : ℂ → E)
    (hu : DifferentiableOn ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im})
    (hbdry : ∀ z : ℂ, ‖z‖ < 1 → z.im = 0 → u z ∈ L) (z : ℂ) (hz : ‖z‖ < 1) (hz0 : z.im = 0) :
    fderivWithin ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} z 1 ∈ L :=
  fderivWithin_halfDisk_one_mem_of_real_aux L hLc u hu hbdry z hz hz0
