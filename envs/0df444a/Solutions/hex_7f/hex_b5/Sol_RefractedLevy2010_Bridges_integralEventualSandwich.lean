-- Prove2me | solution 1 for RefractedLevy2010.Bridges.integralEventualSandwich
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:59:38.919953+00:00
-- url     : https://prove2.me/submissions/8554c1d2-6d47-449b-a743-eefd36aea79e

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (f : ℕ → Ω → ℝ) (L U : Ω → ℝ)
    (hf : ∀ n, Measurable (f n)) (hL : Measurable L) (hU : Measurable U)
    (hb : ∀ n ω, 0 ≤ f n ω ∧ f n ω ≤ 1)
    (hLU : ∀ ω, 0 ≤ L ω ∧ L ω ≤ U ω ∧ U ω ≤ 1)
    (h : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, L ω ≤ f n ω ∧ f n ω ≤ U ω)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n in atTop,
      (∫ ω, L ω ∂P) - η < (∫ ω, f n ω ∂P) ∧
      (∫ ω, f n ω ∂P) < (∫ ω, U ω ∂P) + η := by
  let g (n : ℕ) (ω : Ω) := max (L ω) (min (U ω) (f n ω))
  have hgm (n : ℕ) : Measurable (g n) := hL.max (hU.min (hf n))
  have hgB (n : ℕ) (ω : Ω) : L ω ≤ g n ω ∧ g n ω ≤ U ω :=
    ⟨le_max_left _ _,max_le (hLU ω).2.1 (min_le_left _ _)⟩
  have iL : Integrable L P := (integrable_const (1 : ℝ)).mono hL.aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hLU ω).1,abs_one] using
        (hLU ω).2.1.trans (hLU ω).2.2)
  have iU : Integrable U P := (integrable_const (1 : ℝ)).mono hU.aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      have hn : 0 ≤ U ω := (hLU ω).1.trans (hLU ω).2.1
      simpa only [Real.norm_eq_abs,abs_of_nonneg hn,abs_one] using (hLU ω).2.2)
  have ig (n : ℕ) : Integrable (g n) P := (integrable_const (1 : ℝ)).mono (hgm n).aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg ((hLU ω).1.trans (hgB n ω).1),abs_one] using
        (hgB n ω).2.trans (hLU ω).2.2)
  have iF (n : ℕ) : Integrable (f n) P := (integrable_const (1 : ℝ)).mono (hf n).aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hb n ω).1,abs_one] using (hb n ω).2)
  have limit : Tendsto (fun n => ∫ ω, f n ω - g n ω ∂P) atTop
      (𝓝 (∫ ω, (0 : ℝ) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro n
      exact ((hf n).sub (hgm n)).aestronglyMeasurable
    · exact integrable_const 1
    · intro n
      refine Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith [(hb n ω).1,(hb n ω).2,(hLU ω).1,(hLU ω).2.2,(hgB n ω).1,(hgB n ω).2]
    · filter_upwards [h] with ω hω
      apply tendsto_const_nhds.congr'
      filter_upwards [hω] with n hn
      simp [g,min_eq_right hn.2,max_eq_right hn.1]
  rw [integral_const,smul_zero] at limit
  filter_upwards [(tendsto_order.mp limit).1 (-η) (by linarith),
    (tendsto_order.mp limit).2 η hη] with n hnL hnU
  have hX₁ := integral_mono iL (ig n) (fun ω => (hgB n ω).1)
  have hX₂ := integral_mono (ig n) iU (fun ω => (hgB n ω).2)
  have he : (∫ ω, f n ω-g n ω ∂P) = (∫ ω, f n ω ∂P) - (∫ ω, g n ω ∂P) :=
    integral_sub (iF n) (ig n)
  rw [he] at hnL hnU
  constructor <;> linarith
