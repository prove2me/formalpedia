-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.continuous_q_scale_matches_reflected_chapter_eight
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T11:52:01.170498+00:00
-- url     : https://prove2.me/submissions/25a8022f-6a0d-438f-a7ee-98da16077b6f

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_fd.hex_bf.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch08 Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows IsScaleFunction)

theorem solution
    (T : Mechanism.Parameters) (ψ V : ℝ → ℝ) (q : Time)
    (hψ : ∀ θ : ℝ, 0 ≤ θ → ψ θ = Mechanism.psi T (Real.toNNReal θ))
    (hPos : ∀ θ : ℝ, Phi ψ (q : ℝ) < θ → (q : ℝ) < ψ θ)
    (hV : IsQScale ψ (q : ℝ) V) (W : Time → ℝ) (hW : IsScaleFunction T q W)
    (hCont : Continuous W) :
    ∀ y : ℝ, 0 ≤ y → V y = W (Real.toNNReal y) := by
  let w := fun y : ℝ => W (Real.toNNReal y)
  have hw : Continuous w := hCont.comp continuous_real_toNNReal
  have hEq : ∀ y : ℝ, 0 < y → V y = w y := by
    apply AvramDividend.Classical.continuousOn_Ioi_eq_of_laplace_eq V w (Phi ψ (q : ℝ))
      (hV.2.2.2.1.mono Ioi_subset_Ici_self) hw.continuousOn
      (fun y _ => hV.2.2.1 y) (fun y _ => hW.1 _)
    intro θ hθ
    have hθ0 : 0 ≤ θ := hV.1.2.1.1.trans hθ.le
    have hVI := hV.2.2.2.2.2 θ hθ0 hθ
    let f := fun y : ℝ => Real.exp (-θ*y) * w y
    have hf : Measurable f := Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id) |>.mul hw.measurable
    have hnon : ∀ y : ℝ, 0 ≤ f y := fun y => mul_nonneg (Real.exp_nonneg _) (hW.1 _)
    have hL : (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (f y)) =
        ENNReal.ofReal (1 / (ψ θ - (q : ℝ))) := by
      have H := hW.2 (Real.toNNReal θ) (by simpa only [← hψ θ hθ0] using hPos θ hθ)
      simp only [Real.coe_toNNReal θ hθ0, ← hψ θ hθ0] at H
      rw [← H]
      apply lintegral_congr
      intro y
      simp only [f, w, ENNReal.ofReal_mul (Real.exp_nonneg _), neg_mul]
    have hI : IntegrableOn f (Ioi (0 : ℝ)) := by
      apply (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
        (Eventually.of_forall hnon)).1
      rw [hL]
      exact ENNReal.ofReal_ne_top
    refine ⟨hVI.1, hI, ?_⟩
    rw [hVI.2, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnon)
      hf.aestronglyMeasurable, hL,
      ENNReal.toReal_ofReal (div_nonneg zero_le_one (sub_nonneg.mpr (hPos θ hθ).le)), one_div]
  intro y hy
  rcases eq_or_lt_of_le hy with h|h
  · subst y
    have hev : ∀ᶠ y : ℝ in nhdsWithin 0 (Ioi 0), y ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    exact tendsto_nhds_unique_of_eventuallyEq
      ((hV.2.2.2.1 0 (by simp)).mono Ioi_subset_Ici_self)
      hw.continuousAt.continuousWithinAt
      (hev.mono hEq)
  · exact hEq y h



