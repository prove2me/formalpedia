-- Prove2me | solution 1 for RMT.cast_add_sq_le_sq_sqrt_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:59:49.579513+00:00
-- url     : https://prove2.me/submissions/718a7c1c-840f-45e4-95a9-b9c3bdeb02bb

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    (n : ℝ) + t ^ 2 ≤ (√(n : ℝ) + t) ^ 2 := by
  have hsqrt_n_sq : √(n : ℝ) ^ 2 = (n : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg n)
  have hnt : 0 ≤ 2 * √(n : ℝ) * t := by positivity
  calc
    (n : ℝ) + t ^ 2 ≤ (n : ℝ) + t ^ 2 + 2 * √(n : ℝ) * t := by
      nlinarith
    _ = (√(n : ℝ) + t) ^ 2 := by
      nlinarith [hsqrt_n_sq]
end RMT
