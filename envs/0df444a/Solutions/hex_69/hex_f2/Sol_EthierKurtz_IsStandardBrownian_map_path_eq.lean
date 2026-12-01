-- Prove2me | solution 1 for EthierKurtz.IsStandardBrownian.map_path_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:20:02.926828+00:00
-- url     : https://prove2.me/submissions/d1f5b4b4-7b03-4f15-9d73-589e2059f048

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace EthierKurtz

variable {d : ℕ}

/-- finite-dimensional law of a standard BM -/
lemma IsStandardBrownian.map_restrict_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d} (hW : IsStandardBrownian P W)
    (I : Finset ℝ≥0) :
    P.map (fun ω => I.restrict (fun t => W t ω)) =
      (Measure.pi (fun _ : Fin d => BrownianReal.projectiveFamily I)).map
        (fun (a : Fin d → I → ℝ) (t : I) => (WithLp.toLp 2 (fun i => a i t) : SDEState d)) := by
  obtain ⟨hmeas, -, hBr, hind⟩ := hW
  have hcoord : ∀ i : Fin d, Measurable (fun ω => I.restrict (fun t => W t ω i)) := by
    intro i
    apply measurable_pi_lambda
    intro t
    exact (measurable_pi_apply i |>.comp ((PiLp.continuous_ofLp 2 _).measurable)).comp (hmeas t)
  have hind' : iIndepFun (fun (i : Fin d) ω => I.restrict (fun t => W t ω i)) P := by
    have := hind.comp (fun _ (p : ℝ≥0 → ℝ) => I.restrict p) (fun _ => Finset.measurable_restrict I)
    exact this
  have hlaw : P.map (fun ω (i : Fin d) => I.restrict (fun t => W t ω i)) =
      Measure.pi (fun _ : Fin d => BrownianReal.projectiveFamily I) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i => (hcoord i).aemeasurable)).mp hind']
    congr 1
    funext i
    exact ((hBr i).hasLaw I).map_eq
  have hΨ : Measurable
      (fun (a : Fin d → I → ℝ) (t : I) => (WithLp.toLp 2 (fun i => a i t) : SDEState d)) := by
    apply measurable_pi_lambda
    intro t
    exact (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_lambda _ (fun i => (measurable_pi_apply t).comp (measurable_pi_apply i)))
  rw [← hlaw, Measure.map_map hΨ (measurable_pi_lambda _ hcoord)]
  rfl

lemma IsStandardBrownian.measurable_path {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → SDEState d} (hW : IsStandardBrownian P W) :
    Measurable (fun ω t => W t ω) := measurable_pi_lambda _ hW.1

theorem IsStandardBrownian.map_path_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (W : ℝ≥0 → Ω → SDEState d) (W' : ℝ≥0 → Ω' → SDEState d)
    (hW : IsStandardBrownian P W) (hW' : IsStandardBrownian P' W') :
    P.map (fun ω t => W t ω) = P'.map (fun ω t => W' t ω) := by
  have h1 : IsProjectiveLimit (P.map (fun ω t => W t ω))
      (fun I => P.map (fun ω => I.restrict (fun t => W t ω))) := by
    intro I
    rw [Measure.map_map (Finset.measurable_restrict I) hW.measurable_path]
    rfl
  have h2 : IsProjectiveLimit (P'.map (fun ω t => W' t ω))
      (fun I => P.map (fun ω => I.restrict (fun t => W t ω))) := by
    intro I
    rw [Measure.map_map (Finset.measurable_restrict I) hW'.measurable_path]
    show P'.map (fun ω => I.restrict (fun t => W' t ω)) = P.map (fun ω => I.restrict (fun t => W t ω))
    rw [hW.map_restrict_eq I, hW'.map_restrict_eq I]
  have : ∀ I : Finset ℝ≥0, IsFiniteMeasure (P.map (fun ω => I.restrict (fun t => W t ω))) :=
    fun I => inferInstance
  exact h1.unique h2

theorem IsStandardBrownian.shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → SDEState d} (hW : IsStandardBrownian P W) (t₀ : ℝ≥0) :
    IsStandardBrownian P (fun t ω => W (t₀ + t) ω - W t₀ ω) := by
  obtain ⟨hmeas, hcont, hBr, hind⟩ := hW
  refine ⟨fun t => (hmeas _).sub (hmeas _), fun ω => ?_, fun i => ?_, ?_⟩
  · exact ((hcont ω).comp (continuous_const.add continuous_id)).sub continuous_const
  · have := (hBr i).shift t₀
    convert this using 1
    funext t ω
    simp
  · have hS : Measurable (fun (p : ℝ≥0 → ℝ) (t : ℝ≥0) => p (t₀ + t) - p t₀) := by
      apply measurable_pi_lambda
      intro t
      exact (measurable_pi_apply _).sub (measurable_pi_apply _)
    have := hind.comp (fun _ (p : ℝ≥0 → ℝ) (t : ℝ≥0) => p (t₀ + t) - p t₀) (fun _ => hS)
    convert this using 1
    funext i ω t
    simp

end EthierKurtz

open EthierKurtz MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem solution {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] (W : ℝ≥0 → Ω → SDEState d) (W' : ℝ≥0 → Ω' → SDEState d)
    (hW : IsStandardBrownian P W) (hW' : IsStandardBrownian P' W') :
    P.map (fun ω t => W t ω) = P'.map (fun ω t => W' t ω) :=
  IsStandardBrownian.map_path_eq P P' W W' hW hW'
