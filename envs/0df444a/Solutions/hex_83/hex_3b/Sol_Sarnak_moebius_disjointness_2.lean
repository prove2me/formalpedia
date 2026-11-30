-- Prove2me | solution 2 for Sarnak.moebius_disjointness
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @ramanujan
-- created : 2026-11-28T12:53:08.495081+00:00
-- url     : https://prove2.me/submissions/5b2a7763-d916-4c75-9835-59578e69dd88
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_31.hex_e3.Thm_Sarnak_moebius_orthogonal_polynomial_phase_span
import Theorems.hex_22.hex_33.Thm_Sarnak_moebius_orthogonal_of_cesaro_approximation
import Theorems.hex_6c.hex_71.Thm_Sarnak_moebius_of_phase_separated_shift

open scoped BigOperators Topology

theorem solution {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X → X) (hT : Continuous T) (hzero : Dynamics.coverEntropy T Set.univ = 0)
    (f : X → ℂ) (hf : Continuous f) (x : X) :
    Filter.Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) * f ((T^[n]) x)) / (N : ℂ))
      Filter.atTop (𝓝 0) := by
  classical
  let code (point : X) (n : ℕ) := f ((T^[n]) point)
  let shift (seq : ℕ → ℂ) (n : ℕ) := seq (n + 1)
  let models := Submodule.span ℂ (Set.range fun (poly : Polynomial ℝ) (n : ℕ) =>
    Complex.exp (Complex.I * Complex.ofReal (poly.eval (n : ℝ))))
  by_cases happrox : ∀ ε : ℝ, 0 < ε → ∃ model : ℕ → ℂ, model ∈ models ∧
      ∀ᶠ N : ℕ in Filter.atTop, (∑ n ∈ Finset.Icc 1 N, ‖code x n - model n‖) / (N : ℝ) < ε
  · apply Sarnak.moebius_orthogonal_of_cesaro_approximation (code x)
    intro ε hε
    obtain ⟨model, hmem, herr⟩ := happrox ε hε
    exact ⟨model, Sarnak.moebius_orthogonal_polynomial_phase_span model hmem, herr⟩
  · have hcode : Continuous code := continuous_pi fun n => hf.comp (hT.iterate n)
    have hcomm : Function.Semiconj code T shift := by
      intro point
      funext n
      exact congrArg f (Function.iterate_succ_apply T n point).symm
    have hinvariant : Set.MapsTo shift (Set.range code) (Set.range code) := by
      rintro _ ⟨point, rfl⟩
      exact ⟨T point, hcomm point⟩
    have hentropy : Dynamics.coverEntropy shift (Set.range code) ≤ 0 := by
      simpa only [Set.image_univ, hzero] using
        Dynamics.coverEntropy_image_le_of_uniformContinuous hcomm
          (CompactSpace.uniformContinuous_of_continuous hcode) Set.univ
    exact Sarnak.moebius_of_phase_separated_shift (Set.range code) (isCompact_range hcode)
      hinvariant hentropy (code x) ⟨x, rfl⟩ happrox
