-- Prove2me | solution 1 for GlobalTheory.ParamSchwartz.iteratedIntegral_clm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:46:19.34304+00:00
-- url     : https://prove2.me/submissions/e9d4551e-1001-401b-b5f5-bcedc758b2a9

import Mathlib
import Definitions.hex_a0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzValuedIntegralLinear
import Theorems.hex_d1.hex_f8.Thm_GlobalTheory_ParamSchwartz_iteratedFDeriv_integral_eq
import Theorems.hex_1c.hex_55.Thm_GlobalTheory_ParamSchwartz_contDiff_integral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.ParamSchwartz
namespace GlobalTheory.ParamSchwartz
theorem _root_.solution : ∀ {D₁ D₂ Ω₁ Ω₂ : Type} [NormedAddCommGroup D₁] [NormedSpace ℝ D₁] [NormedAddCommGroup D₂] [NormedSpace ℝ D₂]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (m₁ : Measure Ω₁) (m₂ : Measure Ω₂) [IsFiniteMeasure m₁] [SFinite m₂]
    (G : SchwartzMap D₁ ℂ → Ω₁ → Ω₂ → SchwartzMap D₂ ℂ),
    (∀ (a b : ℂ) (f f' : SchwartzMap D₁ ℂ) k l, G (a • f + b • f') k l = a • G f k l + b • G f' k l) →
    (∀ f (n : ℕ) (y : D₂), StronglyMeasurable (Function.uncurry fun k l => iteratedFDeriv ℝ n (⇑(G f k l)) y)) →
    (∀ a n : ℕ, ∃ (s : Finset (ℕ × ℕ)) (C : ℝ) (w : Ω₂ → ℝ), Integrable w m₂ ∧
      ∀ f k l, SchwartzMap.seminorm ℂ a n (G f k l) ≤ C * w l * (s.sup (schwartzSeminormFamily ℂ D₁ ℂ)) f) →
    ∃ T : SchwartzMap D₁ ℂ →L[ℂ] SchwartzMap D₂ ℂ, ∀ f, ⇑(T f) = fun y => ∫ k, ∫ l, G f k l y ∂m₂ ∂m₁ := by
  intro D₁ D₂ Ω₁ Ω₂ _ _ _ _ _ _ m₁ m₂ _ _ G hlin hmeas hbd
  set μ := m₁.prod m₂ with hμ
  have hadd : ∀ f f' k l, G (f + f') k l = G f k l + G f' k l := fun f f' k l => by
    simpa using hlin 1 1 f f' k l
  have hsm : ∀ (a : ℂ) f k l, G (a • f) k l = a • G f k l := fun a f k l => by
    simpa using hlin a 0 f f k l
  choose s C w hw hC using hbd
  have hwint : ∀ a n, Integrable (fun t : Ω₁ × Ω₂ => |w a n t.2|) μ := fun a n => by
    exact (hw a n).abs.comp_snd m₁
  have key : ∀ a n f k l, SchwartzMap.seminorm ℂ a n (G f k l) ≤
      |C a n| * |w a n l| * (s a n).sup (schwartzSeminormFamily ℂ D₁ ℂ) f := by
    intro a n f k l
    refine (hC a n f k l).trans ?_
    have hp : 0 ≤ (s a n).sup (schwartzSeminormFamily ℂ D₁ ℂ) f := apply_nonneg _ _
    rw [← abs_mul]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) hp
  have hbint : ∀ a n f, Integrable (fun t : Ω₁ × Ω₂ =>
      |C a n| * |w a n t.2| * (s a n).sup (schwartzSeminormFamily ℂ D₁ ℂ) f) μ := fun a n f =>
    ((hwint a n).const_mul |C a n|).mul_const _
  have hbd' : ∀ f n (t : Ω₁ × Ω₂) y, ‖iteratedFDeriv ℝ n (G f t.1 t.2) y‖ ≤
      |C 0 n| * |w 0 n t.2| * (s 0 n).sup (schwartzSeminormFamily ℂ D₁ ℂ) f := fun f n t y =>
    (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ _ _ _).trans (key 0 n f t.1 t.2)
  have hm' : ∀ f (n : ℕ) y, AEStronglyMeasurable
      (fun t : Ω₁ × Ω₂ => iteratedFDeriv ℝ n (G f t.1 t.2) y) μ :=
    fun f n y => (hmeas f n y).aestronglyMeasurable
  have hsmooth : ∀ f (t : Ω₁ × Ω₂), ContDiff ℝ ∞ (⇑(G f t.1 t.2)) := fun f t => (G f t.1 t.2).smooth ⊤
  have hval : ∀ f y, Integrable (fun t : Ω₁ × Ω₂ => G f t.1 t.2 y) μ := by
    intro f y
    have h0 := (hbint 0 0 f).mono' (hm' f 0 y) (ae_of_all _ fun t => hbd' f 0 t y)
    have := (continuousMultilinearCurryFin0 ℝ D₂ ℂ).toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp h0
    simpa using this
  have hprod : ∀ f, (fun y => ∫ k, ∫ l, G f k l y ∂m₂ ∂m₁) = fun y => ∫ t, G f t.1 t.2 y ∂μ :=
    fun f => funext fun y => (integral_prod _ (hval f y)).symm
  have hprod' : ∀ f y, ∫ k, ∫ l, G f k l y ∂m₂ ∂m₁ = ∫ t, G f t.1 t.2 y ∂μ :=
    fun f y => congrFun (hprod f) y
  refine ⟨SchwartzMap.mkCLM (σ := RingHom.id ℂ) (fun f y => ∫ k, ∫ l, G f k l y ∂m₂ ∂m₁)
    ?_ ?_ ?_ ?_, fun f => rfl⟩
  · intro f f' y
    simp only [hprod']
    rw [← integral_add (hval f y) (hval f' y)]
    congr 1
    funext t
    rw [hadd]
    rfl
  · intro a f y
    simp only [hprod', RingHom.id_apply]
    rw [← integral_smul]
    congr 1
    funext t
    rw [hsm]
    rfl
  · intro f
    rw [hprod f]
    exact contDiff_integral (μ := μ) (fun t => ⇑(G f t.1 t.2)) (hsmooth f) (hm' f) _
      (fun n => hbint 0 n f) (hbd' f)
  · intro n
    refine ⟨s n.1 n.2, |C n.1 n.2| * ∫ t, |w n.1 n.2 t.2| ∂μ,
      mul_nonneg (abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _), fun f y => ?_⟩
    rw [hprod f, iteratedFDeriv_integral_eq (μ := μ) (fun t => ⇑(G f t.1 t.2)) (hsmooth f) (hm' f) _
      (fun n => hbint 0 n f) (hbd' f)]
    calc ‖y‖ ^ n.1 * ‖∫ t, iteratedFDeriv ℝ n.2 (G f t.1 t.2) y ∂μ‖
        = ‖∫ t, (‖y‖ ^ n.1) • iteratedFDeriv ℝ n.2 (G f t.1 t.2) y ∂μ‖ := by
          rw [integral_smul, norm_smul, norm_pow, norm_norm]
      _ ≤ ∫ t, |C n.1 n.2| * |w n.1 n.2 t.2| * (s n.1 n.2).sup (schwartzSeminormFamily ℂ D₁ ℂ) f ∂μ := by
          refine norm_integral_le_of_norm_le (hbint n.1 n.2 f) (ae_of_all _ fun t => ?_)
          rw [norm_smul, norm_pow, norm_norm]
          exact (SchwartzMap.le_seminorm ℂ _ _ _ _).trans (key n.1 n.2 f t.1 t.2)
      _ = |C n.1 n.2| * (∫ t, |w n.1 n.2 t.2| ∂μ) * (s n.1 n.2).sup (schwartzSeminormFamily ℂ D₁ ℂ) f := by
          rw [integral_mul_const, integral_const_mul]
end GlobalTheory.ParamSchwartz
