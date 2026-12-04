-- Prove2me | solution 1 for RoughSurfaceScattering.tsp_trace_energy
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T00:45:32.821785+00:00
-- url     : https://prove2.me/submissions/3da407a3-7e63-4535-bc00-cd25ec483189
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_9f.hex_04.Thm_RoughSurfaceScattering_tsp_trace_energy_ineq

open MeasureTheory Filter Topology
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (wp wm : R2 → ℂ) (hp hm : ℝ) (Dwp Dwm : R2 → (R2 →L[ℝ] ℂ))
    (hhp : fsup f < hp) (hhm : hm < finf f)
    (hcp : ContDiffOn ℝ 2 wp (Dplus f)) (hcm : ContDiffOn ℝ 2 wm (Dminus f))
    (hbp : IsBC1On (stripPlus f hp) wp Dwp) (hbm : IsBC1On (stripMinus f hm) wm Dwm)
    (hHp : IsHelmholtzOn (Dplus f) kp wp) (hHm : IsHelmholtzOn (Dminus f) km wm)
    (ht1 : ∀ s, wp (gpt f s) - wm (gpt f s) = 0)
    (ht2 : ∀ s, Dwp (gpt f s) (normal f s) - (μ : ℂ) * Dwm (gpt f s) (normal f s) = 0)
    (hgr : ∃ β C : ℝ, (∀ x ∈ Dplus f, 1 ≤ |x 1| → |x 1| ^ β * ‖wp x‖ ≤ C) ∧
      ∀ x ∈ Dminus f, 1 ≤ |x 1| → |x 1| ^ β * ‖wm x‖ ≤ C)
    (hup : IsUPRC (Dplus f) kp wp) (hdm : IsDPRC (Dminus f) km wm) :
    Continuous (fun s => wm (gpt f s)) ∧ (∃ M, ∀ s, ‖wm (gpt f s)‖ ≤ M) ∧
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∃ R : ℝ → ℝ, Tendsto R atTop (𝓝 0) ∧ ∀ A : ℝ, 0 < A →
      ∫ t in Set.Icc (-A) A, ‖wm (gpt f t)‖ ^ 2 ≤
        C0 * ((∫ s in Set.Icc (-A) A,
            ((∫ t, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖wm (gpt f t)‖) -
              ∫ t in Set.Icc (-A) A, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖wm (gpt f t)‖) *
            ∫ t in Set.Icc (-A) A, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖wm (gpt f t)‖) +
          (∫ s in (Set.Icc (-A) A)ᶜ,
            (∫ t in Set.Icc (-A) A, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖wm (gpt f t)‖) ^ 2) +
          R A) := by
  have hfc : Continuous f := hf.1.continuous
  have hmem : ∀ s, gpt f s ∈ stripMinus f hm := by
    intro s
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun e : ℝ => pt s (f s - e)) := by unfold pt; fun_prop
      have ht : Tendsto (fun e : ℝ => pt s (f s - e)) (𝓝[>] 0) (𝓝 (gpt f s)) := by
        have := hc.tendsto 0
        simp only [sub_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin] with e (he : (0 : ℝ) < e)
      show (pt s (f s - e)) 1 < f ((pt s (f s - e)) 0)
      simp [pt]; linarith
    · show ¬ (gpt f s) 1 < hm
      have : finf f ≤ f s := by
        obtain ⟨-, -, ⟨C, hC⟩, -, -⟩ := hf
        exact ciInf_le ⟨-C, by rintro _ ⟨t, rfl⟩; have := hC t; rw [abs_le] at this; linarith⟩ s
      simp [gpt, pt]; linarith
  have hgc : Continuous (gpt f) := by unfold gpt pt; fun_prop
  obtain ⟨M, hM⟩ := hbm.2
  refine ⟨hbm.1.1.comp_continuous hgc hmem, ⟨M, fun s => (hM _ (hmem s)).1⟩, ?_⟩
  exact tsp_trace_energy_ineq f hf kp km μ hpar wp wm hp hm Dwp Dwm hhp hhm hcp hcm hbp hbm hHp hHm
    ht1 ht2 hgr hup hdm
