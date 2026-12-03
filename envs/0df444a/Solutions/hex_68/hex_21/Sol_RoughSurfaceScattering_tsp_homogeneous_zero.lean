-- Prove2me | solution 1 for RoughSurfaceScattering.tsp_homogeneous_zero
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T07:49:46.003177+00:00
-- url     : https://prove2.me/submissions/e23d58fc-db0b-4e9e-a024-4c7736d24b11
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_89.hex_4d.Thm_RoughSurfaceScattering_tsp_trace_energy
import Theorems.hex_2c.hex_4d.Thm_RoughSurfaceScattering_tsp_zero_of_trace_zero
import Theorems.hex_5e.hex_bb.Thm_RoughSurfaceScattering_lemma32_l2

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
    (∀ x ∈ Dplus f, wp x = 0) ∧ ∀ x ∈ Dminus f, wm x = 0 := by
  obtain ⟨hcont, ⟨M, hM⟩, C0, hC0, R, hR, hE⟩ := tsp_trace_energy f hf kp km μ hpar wp wm hp hm
    Dwp Dwm hhp hhm hcp hcm hbp hbm hHp hHm ht1 ht2 hgr hup hdm
  set w : ℝ → ℂ := fun s => wm (gpt f s) with hw_def
  -- for every ε > 0, Lemma 3.2 gives ∫ |w|² ≤ ε
  have hsmall : ∀ ε : ℝ, 0 < ε → Integrable (fun t => ‖w t‖ ^ 2) volume ∧
      ∫ t, ‖w t‖ ^ 2 ≤ ε := by
    intro ε hε
    have hT : Tendsto (fun A => C0 * R A) atTop (𝓝 0) := by
      simpa using hR.const_mul C0
    obtain ⟨A1, hA1⟩ := eventually_atTop.mp (hT.eventually (Iic_mem_nhds hε))
    refine lemma32_l2 w hcont.aestronglyMeasurable M hM C0 ε (max A1 0) hC0 hε.le
      (le_max_right _ _) ?_
    intro A hA
    have hApos : 0 < A := lt_of_le_of_lt (le_max_right _ _) hA
    have h1 := hE A hApos
    have h2 : C0 * R A ≤ ε := hA1 A (le_trans (le_max_left _ _) hA.le)
    have : ∫ t in Set.Icc (-A) A, ‖w t‖ ^ 2 ≤ _ := h1
    nlinarith [this, h2]
  have hint := (hsmall 1 one_pos).1
  have hzero : ∫ t, ‖w t‖ ^ 2 = 0 := by
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      simpa using (hsmall ε hε).2
    · exact integral_nonneg fun t => by positivity
  have hae : (fun t => ‖w t‖ ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun t => by positivity) hint).mp hzero
  have hc2 : Continuous (fun t => ‖w t‖ ^ 2) := (hcont.norm.pow 2)
  have hall : (fun t => ‖w t‖ ^ 2) = 0 := (hc2.ae_eq_iff_eq volume continuous_const).mp hae
  have hw0 : ∀ s, wm (gpt f s) = 0 := by
    intro s
    have := congrFun hall s
    simpa [hw_def] using this
  exact tsp_zero_of_trace_zero f hf kp km μ hpar wp wm hp hm Dwp Dwm hhp hhm hcp hcm hbp hbm
    hHp hHm ht1 ht2 hgr hup hdm hw0
