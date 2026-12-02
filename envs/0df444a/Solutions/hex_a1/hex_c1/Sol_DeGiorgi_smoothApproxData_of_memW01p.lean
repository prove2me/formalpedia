-- Prove2me | solution 1 for DeGiorgi.smoothApproxData_of_memW01p
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:02:16.925172+00:00
-- url     : https://prove2.me/submissions/9e281b69-ff2f-4b3b-bacb-1164580807d2

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_86.hex_a7.Def_DeGiorgi_StampacchiaTruncation
import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} {u : E → ℝ}
    (hu : MemW01p 2 u Ω) :
    ∃ (hw : MemW1pWitness 2 u Ω) (φ : ℕ → E → ℝ),
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      (∀ n, HasCompactSupport (φ n)) ∧
      (∀ n, tsupport (φ n) ⊆ Ω) ∧
      Tendsto (fun n => eLpNorm (fun x => φ n x - u x) 2 (volume.restrict Ω))
        atTop (nhds 0) ∧
      ∀ i : Fin d,
        Tendsto (fun n => eLpNorm
          (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
          2 (volume.restrict Ω))
          atTop (nhds 0) := by
  simpa [MemW01p] using hu.2
end DeGiorgi
