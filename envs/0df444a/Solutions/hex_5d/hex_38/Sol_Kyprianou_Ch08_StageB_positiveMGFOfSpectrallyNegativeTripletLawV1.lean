-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.positiveMGFOfSpectrallyNegativeTripletLawV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:19:14.48618+00:00
-- url     : https://prove2.me/submissions/91abd5ea-bf36-4379-9549-9438680d847a

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_8f.hex_ab.Thm_Kyprianou_Ch08_StageB_source_result81_weak_moment_transfer
import Theorems.hex_98.hex_7a.Thm_Kyprianou_Ch08_StageB_source_result81_triplet_finite_jump_approximation
import Theorems.hex_26.hex_ed.Thm_FamousTheorems_levy_continuity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (T : LevyKhintchineTriple) (hneg : T.levyMeasure (Ici (0 : ℝ)) = 0)
    (σ : ℝ) (hσ : σ^2 = (T.gaussianVariance : ℝ)) (t : ℝ≥0)
    (μ : ProbabilityMeasure ℝ)
    (hChar : ∀ ξ : ℝ, charFun (μ : Measure ℝ) ξ =
      Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent T ξ))
    (β : ℝ) (hβ : 0 ≤ β) :
    Integrable (fun x : ℝ => Real.exp (β*x)) (μ : Measure ℝ) ∧
    (∫ x : ℝ, Real.exp (β*x) ∂(μ : Measure ℝ)) =
      Real.exp ((t : ℝ)*tripletLaplace (-T.drift) σ T.levyMeasure β) := by
  obtain ⟨μs,hξ,hB⟩ := source_result81_triplet_finite_jump_approximation T hneg σ hσ t
  have hweak : Tendsto μs atTop (𝓝 μ) :=
    FamousTheorems.levy_continuity.mpr (fun ξ => by rw [hChar ξ]; exact hξ ξ)
  obtain ⟨hI,hL⟩ := hB β hβ
  obtain ⟨hI2,hL2⟩ := hB (2*β) (mul_nonneg (by norm_num) hβ)
  let C := Real.exp ((t : ℝ)*tripletLaplace (-T.drift) σ T.levyMeasure (2*β)) + 1
  have hbounded := hL2.eventually (Iio_mem_nhds (show
      Real.exp ((t : ℝ)*tripletLaplace (-T.drift) σ T.levyMeasure (2*β)) < C from
      lt_add_of_pos_right _ zero_lt_one))
  have hsq (x : ℝ) : Real.exp (β*x)^2 = Real.exp ((2*β)*x) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  exact source_result81_weak_moment_transfer μs μ hweak _ (by fun_prop)
    (fun x => Real.exp_nonneg _) hI C _
    (hbounded.mono (fun n hn => by
      change (∫ x, Real.exp ((2*β)*x) ∂(μs n : Measure ℝ)) < C at hn
      simp_rw [hsq]
      exact ⟨hI2 n, hn.le⟩)) hL
