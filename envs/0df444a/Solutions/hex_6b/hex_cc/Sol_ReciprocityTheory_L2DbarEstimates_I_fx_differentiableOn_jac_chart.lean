-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.I.fx_differentiableOn_jac_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:01:47.014194+00:00
-- url     : https://prove2.me/submissions/51f4d8c1-e5a9-4278-b503-602dca19a24e

import Definitions.hex_32.hex_8f.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_HoloClosedNeed
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_2a.hex_47.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedA
import Theorems.hex_f9.hex_45.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_differentiableOn_wd
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.I
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal ContDiff
noncomputable section
namespace ReciprocityTheory.L2DbarEstimates.I
theorem _root_.solution {M : Type*} [TopologicalSpace M] (n : ℕ) (z : M → V n)
    (g : Fin n → M → ℂ) (hg : ∀ i, Holo n z (g i)) (e : OpenPartialHomeomorph M (V n))
    (he : IsChart n z e) : DifferentiableOn ℂ (fun y => jac n z g (e.symm y)) e.target := by
  have key : ∀ (f : M → ℂ) (k : Fin n) (y : V n), y ∈ e.target →
      d n z k f (e.symm y) = wd n k (f ∘ e.symm) y := by
    intro f k y hy
    have hx : e.symm y ∈ e.source := e.map_target hy
    have hzx : z (e.symm y) = y := by rw [he hx, e.right_inv hy]
    have hex : ∃ e' : OpenPartialHomeomorph M (V n), IsChart n z e' ∧ e.symm y ∈ e'.source :=
      ⟨e, he, hx⟩
    unfold d
    rw [dif_pos hex, hzx]
    obtain ⟨he', hx'⟩ := Classical.choose_spec hex
    have hev : (f ∘ (Classical.choose hex).symm) =ᶠ[𝓝 y] (f ∘ e.symm) := by
      have h1 : ∀ᶠ w in 𝓝 y, w ∈ e.target := e.open_target.mem_nhds hy
      have h2 : ∀ᶠ w in 𝓝 y, e.symm w ∈ (Classical.choose hex).source :=
        (e.continuousAt_symm hy).preimage_mem_nhds ((Classical.choose hex).open_source.mem_nhds hx')
      filter_upwards [h1, h2] with w hw1 hw2
      simp only [Function.comp]
      congr 1
      have hw : (Classical.choose hex) (e.symm w) = w := by
        rw [← he' hw2, he (e.map_target hw1), e.right_inv hw1]
      calc (Classical.choose hex).symm w
          = (Classical.choose hex).symm ((Classical.choose hex) (e.symm w)) := by rw [hw]
        _ = e.symm w := (Classical.choose hex).left_inv hw2
    unfold wd
    rw [hev.fderiv_eq]
  have hwd : ∀ i k, DifferentiableOn ℂ (wd n k (g i ∘ e.symm)) e.target :=
    fun i k => fx_differentiableOn_wd k _ e.target e.open_target (hg i e he)
  have hform : (fun y => (Matrix.of fun i k => wd n k (g i ∘ e.symm) y).det) =
      fun y => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i, wd n i (g (σ i) ∘ e.symm) y := by
    funext y
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    rfl
  have hdet : DifferentiableOn ℂ (fun y => (Matrix.of fun i k => wd n k (g i ∘ e.symm) y).det)
      e.target := by
    rw [hform]
    have hp : ∀ σ : Equiv.Perm (Fin n), DifferentiableOn ℂ
        (fun y => ∏ i, wd n i (g (σ i) ∘ e.symm) y) e.target := by
      intro σ
      have hs : ∀ s : Finset (Fin n), DifferentiableOn ℂ
          (fun y => ∏ i ∈ s, wd n i (g (σ i) ∘ e.symm) y) e.target := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [differentiableOn_const]
        | insert a s ha ih =>
          simp only [Finset.prod_insert ha]
          first
            | exact (hwd (σ a) a).mul ih
            | exact (hwd (σ a) a).fun_mul ih
      exact hs Finset.univ
    have hq : ∀ σ : Equiv.Perm (Fin n), DifferentiableOn ℂ
        (fun y => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, wd n i (g (σ i) ∘ e.symm) y) e.target := by
      intro σ
      first
        | exact (hp σ).const_mul _
        | exact (differentiableOn_const _).fun_mul (hp σ)
        | exact (differentiableOn_const _).mul (hp σ)
    first
      | exact DifferentiableOn.sum fun σ _ => hq σ
      | exact DifferentiableOn.fun_sum fun σ _ => hq σ
  refine hdet.congr fun y hy => ?_
  unfold jac
  congr 1
  ext i k
  simp only [Matrix.of_apply]
  exact key _ _ y hy
end ReciprocityTheory.L2DbarEstimates.I
