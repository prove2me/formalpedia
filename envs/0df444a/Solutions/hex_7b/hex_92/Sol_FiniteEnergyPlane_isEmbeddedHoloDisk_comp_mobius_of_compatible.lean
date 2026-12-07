-- Prove2me | solution 1 for FiniteEnergyPlane.isEmbeddedHoloDisk_comp_mobius_of_compatible
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-06T18:26:32.908572+00:00
-- url     : https://prove2.me/submissions/88a57ded-17d1-4ade-ae1a-957f46e5385f

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_23.hex_df.Thm_FiniteEnergyPlane_mobius_disk_automorphism
import Theorems.hex_4e.hex_69.Thm_FiniteEnergyPlane_hasLoopWind_comp_of_map_add_one
import Theorems.hex_68.hex_ac.Thm_FiniteEnergyPlane_energy_comp_of_injOn
import Theorems.hex_29.hex_32.Thm_FiniteEnergyPlane_isJHolomorphicOn_comp_of_differentiableAt
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem isEmbeddedHoloDisk_comp_mobius_of_compatible_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (e : ℂ → V 1)
    (z₀ : ℂ) (A : Set ℂ) (w : ℂ → V 1) (hw : IsEmbeddedHoloDisk H J e z₀ A w) (a : ℂ)
    (ha : ‖a‖ < 1) (α : ℝ) :
    IsEmbeddedHoloDisk H J e z₀ A
        (fun z => w (Complex.exp (α * Complex.I) * ((z - a) / (1 - (starRingEnd ℂ) a * z)))) ∧
      (fun z => w (Complex.exp (α * Complex.I) * ((z - a) / (1 - (starRingEnd ℂ) a * z)))) ''
          closedBall 0 1 = w '' closedBall 0 1 := by
  set φ : ℂ → ℂ := fun z => Complex.exp (α * Complex.I) * ((z - a) / (1 - (starRingEnd ℂ) a * z))
    with hφdef
  obtain ⟨hder, hinjφ, himC, himB, ψ, hψc, hψ1, hψ⟩ :=
    mobius_disk_automorphism a ha α φ (fun z => rfl)
  obtain ⟨⟨-, hsm, hne, hhol, hE, c, hc, hwind⟩, hinj, hfd⟩ := hw
  simp only [Finset.coe_empty, Set.diff_empty] at hsm hne hhol hE hinj hfd
  obtain ⟨⟨-, -, hJ2⟩, hpr, haC, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  have hO : IsOpen {y : V 1 | y ≠ 0} := isOpen_compl_singleton
  have hmaps : Set.MapsTo φ (closedBall 0 1) (closedBall 0 1) := fun z hz =>
    himC ▸ Set.mem_image_of_mem φ hz
  have hmapsB : Set.MapsTo φ (ball 0 1) (ball 0 1) := fun z hz =>
    himB ▸ Set.mem_image_of_mem φ hz
  have hφdiff : ∀ z ∈ closedBall (0 : ℂ) 1, DifferentiableAt ℂ φ z := fun z hz =>
    (hder z hz).2.differentiableAt
  have hφcd : ContDiffOn ℝ ∞ φ (closedBall 0 1) := by
    intro z hz
    have hq := (hder z hz).1
    have : ContDiffAt ℂ ∞ φ z :=
      contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).div
        (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)) hq)
    exact (this.restrict_scalars ℝ).contDiffWithinAt
  have hwd : ∀ y ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ w y := fun y hy => (hhol y hy).1
  have hU : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall 0 1)
      (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · simp
  · simp only [Finset.coe_empty, Set.diff_empty]
    exact hsm.comp hφcd hmaps
  · simp only [Finset.coe_empty, Set.diff_empty]
    exact fun z hz => hne _ (hmaps hz)
  · simp only [Finset.coe_empty, Set.diff_empty]
    exact isJHolomorphicOn_comp_of_differentiableAt (Jtilde H J) (ball 0 1) (ball 0 1) w hhol
      (fun z hz => hJ2 _ (hne _ (ball_subset_closedBall hz))) φ
      (fun z hz => ⟨hφdiff z (ball_subset_closedBall hz), hmapsB hz⟩)
  · simp only [Finset.coe_empty, Set.diff_empty]
    obtain ⟨hEq, -⟩ := energy_comp_of_injOn H w φ (ball 0 1) measurableSet_ball
      (fun z hz => hφdiff z (ball_subset_closedBall hz)) (hinjφ.mono ball_subset_closedBall)
      (fun z hz => ((haC.contDiffAt (hO.mem_nhds (hne _ (ball_subset_closedBall (hmapsB hz))))).differentiableAt
        (by simp)).comp (φ z) (hwd _ (hmapsB hz)))
      (fun z hz => ((hpr.contDiffAt (hO.mem_nhds (hne _ (ball_subset_closedBall (hmapsB hz))))).differentiableAt
        (by simp)).comp (φ z) (hwd _ (hmapsB hz)))
    rw [hEq, himB]; exact hE
  · refine ⟨fun t => c (ψ t), fun t => ⟨(hc (ψ t)).1, ?_⟩, ?_⟩
    · show w (φ (ccwLoop 1 t)) = _
      rw [hψ]; exact (hc _).2
    · exact hasLoopWind_comp_of_map_add_one hwind ψ hψc hψ1
  · simp only [Finset.coe_empty, Set.diff_empty]
    exact hinj.comp hinjφ hmaps
  · simp only [Finset.coe_empty, Set.diff_empty]
    intro z hz
    have hd := (hder z hz).2
    have hfφ : HasFDerivAt φ ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (Complex.exp (α * Complex.I) * (1 - (starRingEnd ℂ) a * a) /
          (1 - (starRingEnd ℂ) a * z) ^ 2)).restrictScalars ℝ) z :=
      hd.hasFDerivAt.restrictScalars ℝ
    have hcomp : fderivWithin ℝ (fun z => w (φ z)) (closedBall 0 1) z =
        (fderivWithin ℝ w (closedBall 0 1) (φ z)).comp
          (fderivWithin ℝ φ (closedBall 0 1) z) :=
      fderivWithin_comp z ((hsm.differentiableOn (by simp)) _ (hmaps hz))
        hfφ.differentiableAt.differentiableWithinAt hmaps (hU z hz)
    rw [hcomp, hfφ.differentiableAt.fderivWithin (hU z hz), hfφ.fderiv]
    refine (hfd _ (hmaps hz)).comp ?_
    have hne0 : Complex.exp (α * Complex.I) * (1 - (starRingEnd ℂ) a * a) /
        (1 - (starRingEnd ℂ) a * z) ^ 2 ≠ 0 := by
      have h1 : 1 - (starRingEnd ℂ) a * a ≠ 0 := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        intro h
        have h' : ((‖a‖ ^ 2 : ℝ) : ℂ) = 1 := by linear_combination -h
        have h2 : ‖a‖ ^ 2 = 1 := by exact_mod_cast h'
        nlinarith [norm_nonneg a]
      exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) h1) (pow_ne_zero _ (hder z hz).1)
    intro v1 v2 h
    exact mul_right_cancel₀ hne0 (by simpa using h)
  · show (w ∘ φ) '' _ = _
    rw [Set.image_comp, himC]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (e : ℂ → V 1)
    (z₀ : ℂ) (A : Set ℂ) (w : ℂ → V 1) (hw : IsEmbeddedHoloDisk H J e z₀ A w) (a : ℂ)
    (ha : ‖a‖ < 1) (α : ℝ) :
    IsEmbeddedHoloDisk H J e z₀ A
        (fun z => w (Complex.exp (α * Complex.I) * ((z - a) / (1 - (starRingEnd ℂ) a * z)))) ∧
      (fun z => w (Complex.exp (α * Complex.I) * ((z - a) / (1 - (starRingEnd ℂ) a * z)))) ''
          closedBall 0 1 = w '' closedBall 0 1 :=
  isEmbeddedHoloDisk_comp_mobius_of_compatible_aux H hH J hJ e z₀ A w hw a ha α
