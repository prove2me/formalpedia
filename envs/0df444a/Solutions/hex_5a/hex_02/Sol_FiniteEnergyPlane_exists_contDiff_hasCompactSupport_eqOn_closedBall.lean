-- Prove2me | solution 1 for FiniteEnergyPlane.exists_contDiff_hasCompactSupport_eqOn_closedBall
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-28T14:45:27.544034+00:00
-- url     : https://prove2.me/submissions/adf9aee8-5bc5-4e27-b8ad-84376c99c8ab

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Theorems.hex_bc.hex_34.Thm_SmoothJetExtension_contDiff_extension_closed_strip
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct



/-! Child X1 of `disk_dbar_exists_interpolating_pow`: smooth compactly supported extension from
the closed unit disk. -/
namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

theorem exists_contDiff_hasCompactSupport_eqOn_closedBall_aux {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (f : ℂ → F) (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) :
    ∃ g : ℂ → F, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ EqOn g f (closedBall 0 1) := by
  -- cutoffs
  let bIn : ContDiffBump (0 : ℂ) := ⟨1/2, 11/20, by norm_num, by norm_num⟩
  let bOut : ContDiffBump (0 : ℂ) := ⟨3/2, 2, by norm_num, by norm_num⟩
  let χ : ContDiffBump (0 : ℂ) := ⟨3/5, 7/10, by norm_num, by norm_num⟩
  let θ : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩
  let ψ : ℂ → ℝ := fun e => bOut e - bIn e
  have hψc : ContDiff ℝ ∞ ψ := bOut.contDiff.sub bIn.contDiff
  have hψ0 : ∀ e : ℂ, ‖e‖ ≤ 1/2 → ψ e = 0 := by
    intro e he
    have h1 : bOut e = 1 := bOut.one_of_mem_closedBall (by simp; show ‖e‖ ≤ 3/2; linarith)
    have h2 : bIn e = 1 := bIn.one_of_mem_closedBall (by simp; show ‖e‖ ≤ 1/2; linarith)
    simp [ψ, h1, h2]
  have hψ1 : ∀ e : ℂ, 11/20 ≤ ‖e‖ → ‖e‖ ≤ 3/2 → ψ e = 1 := by
    intro e h1 h2
    have h1' : bOut e = 1 := bOut.one_of_mem_closedBall (by simp; show ‖e‖ ≤ 3/2; linarith)
    have h2' : bIn e = 0 := bIn.zero_of_le_dist (by simp; show 11/20 ≤ ‖e‖; linarith)
    simp [ψ, h1', h2']
  have hψout : ∀ e : ℂ, e ∉ closedBall (0 : ℂ) 2 → ψ e = 0 := by
    intro e he
    simp only [mem_closedBall, dist_zero_right, not_le] at he
    have h1' : bOut e = 0 := bOut.zero_of_le_dist (by simp; show 2 ≤ ‖e‖; linarith)
    have h2' : bIn e = 0 := bIn.zero_of_le_dist (by simp; show 11/20 ≤ ‖e‖; linarith)
    simp [ψ, h1', h2']
  -- the strip function
  let m : ℂ × ℝ → ℂ := fun p => ((1 - p.2 / 2) / ‖p.1‖) • p.1
  let q : ℂ × ℝ → F := fun p => ψ p.1 • f (m p)
  have hm_norm : ∀ p : ℂ × ℝ, p.1 ≠ 0 → p.2 ≤ 2 → ‖m p‖ = 1 - p.2 / 2 := by
    intro p hp ht
    have hn : 0 < ‖p.1‖ := norm_pos_iff.mpr hp
    simp only [m, norm_smul, Real.norm_eq_abs, abs_div, abs_norm]
    rw [abs_of_nonneg (by linarith)]
    field_simp
  have hq : ContDiffOn ℝ ∞ q {p : ℂ × ℝ | p.2 ∈ Icc (0 : ℝ) 1} := by
    apply contDiffOn_of_locally_contDiffOn
    intro x hx
    by_cases hx1 : ‖x.1‖ < 1/2
    · refine ⟨{p | ‖p.1‖ < 1/2}, isOpen_lt (continuous_norm.comp continuous_fst)
        continuous_const, hx1, ?_⟩
      apply (contDiffOn_const (c := (0 : F))).congr
      intro p hp
      simp [q, hψ0 p.1 (le_of_lt hp.2)]
    · push_neg at hx1
      refine ⟨{p | 1/4 < ‖p.1‖}, isOpen_lt continuous_const
        (continuous_norm.comp continuous_fst), by simp; linarith, ?_⟩
      have hmc : ContDiffOn ℝ ∞ m {p : ℂ × ℝ | 1/4 < ‖p.1‖} := by
        intro p hp
        have hp0 : p.1 ≠ 0 := by
          intro h; simp [h] at hp; linarith
        apply ContDiffAt.contDiffWithinAt
        show ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => ((1 - p.2 / 2) / ‖p.1‖) • p.1) p
        have h1 : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => (1 - p.2 / 2) / ‖p.1‖) p := by
          apply ContDiffAt.div (contDiffAt_const.sub (contDiffAt_snd.div_const _))
          · exact (contDiffAt_norm ℝ hp0).comp p contDiffAt_fst
          · exact norm_ne_zero_iff.mpr hp0
        exact h1.smul (contDiffAt_fst (p := p))
      apply ContDiffOn.smul (hψc.comp contDiff_fst).contDiffOn
      apply hf.comp (hmc.mono inter_subset_right)
      intro p hp
      have hp0 : p.1 ≠ 0 := by
        intro h; have := hp.2; simp [h] at this; linarith
      have h2 := hp.1
      simp only [mem_setOf_eq, mem_Icc] at h2
      simp only [mem_closedBall, dist_zero_right]
      rw [hm_norm p hp0 (by linarith)]
      linarith
  have hsupp : ∀ p : ℂ × ℝ, p.1 ∉ closedBall (0 : ℂ) 2 → q p = 0 := by
    intro p hp; simp [q, hψout p.1 hp]
  obtain ⟨H, hH, hHq⟩ := SmoothJetExtension.contDiff_extension_closed_strip q hq
    (closedBall (0 : ℂ) 2) (isCompact_closedBall _ _) hsupp
  -- the glued function
  let A : ℂ → F := fun z => χ z • f z
  let B : ℂ → F := fun z => (1 - χ z) • H (z, 2 * (1 - ‖z‖))
  have hA : ContDiff ℝ ∞ A := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : ‖z‖ < 9/10
    · have hzb : z ∈ ball (0 : ℂ) 1 := by simp; linarith
      have hfz : ContDiffAt ℝ ∞ f z :=
        (hf.mono ball_subset_closedBall).contDiffAt (isOpen_ball.mem_nhds hzb)
      exact χ.contDiff.contDiffAt.smul hfz
    · push_neg at hz
      apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      have : {w : ℂ | 4/5 < ‖w‖} ∈ 𝓝 z :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds (by simp; linarith)
      filter_upwards [this] with w hw
      have : χ w = 0 := χ.zero_of_le_dist (by simp; show 7/10 ≤ ‖w‖; have hw' : 4/5 < ‖w‖ := hw; linarith)
      simp [A, this]
  have hB : ContDiff ℝ ∞ B := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : ‖z‖ < 3/5
    · apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      have : {w : ℂ | ‖w‖ < 3/5} ∈ 𝓝 z :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds hz
      filter_upwards [this] with w hw
      have : χ w = 1 := χ.one_of_mem_closedBall (by simp; show ‖w‖ ≤ 3/5; have hw' : ‖w‖ < 3/5 := hw; linarith)
      simp [B, this]
    · push_neg at hz
      have hz0 : z ≠ 0 := by intro h; simp [h] at hz; linarith
      apply (contDiffAt_const.sub χ.contDiff.contDiffAt).smul
      apply hH.contDiffAt.comp
      apply contDiffAt_id.prodMk
      exact contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_norm ℝ hz0))
  have hEq : EqOn (A + B) f (closedBall 0 1) := by
    intro z hz
    simp only [mem_closedBall, dist_zero_right] at hz
    by_cases h6 : ‖z‖ < 3/5
    · have : χ z = 1 := χ.one_of_mem_closedBall (by simp; show ‖z‖ ≤ 3/5; linarith)
      simp [A, B, this]
    · push_neg at h6
      have hz0 : z ≠ 0 := by intro h; simp [h] at h6; linarith
      have hmem : (z, 2 * (1 - ‖z‖)) ∈ {p : ℂ × ℝ | p.2 ∈ Icc (0 : ℝ) 1} := by
        simp only [mem_setOf_eq, mem_Icc]; constructor <;> linarith
      have hHz := hHq hmem
      have hmz : m (z, 2 * (1 - ‖z‖)) = z := by
        simp only [m]
        have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
        have : (1 - 2 * (1 - ‖z‖) / 2) / ‖z‖ = 1 := by field_simp; ring
        rw [this, one_smul]
      have hBz : B z = (1 - χ z) • f z := by
        simp only [B, hHz, q, hmz, hψ1 z (by linarith) (by linarith), one_smul]
      simp only [Pi.add_apply, A, hBz]
      rw [← add_smul]; simp
  refine ⟨fun z => θ z • (A + B) z, θ.contDiff.smul (hA.add hB), ?_, ?_⟩
  · exact θ.hasCompactSupport.smul_right
  · intro z hz
    have : θ z = 1 := θ.one_of_mem_closedBall (by simpa using hz)
    simp [this, hEq hz]

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set
open scoped ContDiff

theorem solution {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (f : ℂ → F) (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) :
    ∃ g : ℂ → F, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ EqOn g f (closedBall 0 1) :=
  exists_contDiff_hasCompactSupport_eqOn_closedBall_aux f hf
