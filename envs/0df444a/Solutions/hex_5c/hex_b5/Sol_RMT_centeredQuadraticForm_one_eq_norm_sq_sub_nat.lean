-- Prove2me | solution 1 for RMT.centeredQuadraticForm_one_eq_norm_sq_sub_nat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:59:29.398086+00:00
-- url     : https://prove2.me/submissions/3e20786b-472b-4fb8-9a9a-dfcc691f3f53

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_0a.hex_b6.Thm_RMT_randomQuadraticForm_one_eq_norm_sq
import Theorems.hex_9b.hex_26.Thm_RMT_integral_randomQuadraticForm_one_eq_nat

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX_sq_int : ∀ i, Integrable (fun ω => X i ω ^ 2) μ)
    (hsecond : ∀ i, ∫ ω, X i ω ^ 2 ∂μ = 1) (ω : Ω) :
    HansonWright.centeredQuadraticForm μ (1 : Matrix (Fin n) (Fin n) ℝ) X ω =
      ‖HansonWright.randomVector X ω‖ ^ 2 - (n : ℝ) := by
  unfold HansonWright.centeredQuadraticForm
  rw [integral_randomQuadraticForm_one_eq_nat hX_sq_int hsecond,
    randomQuadraticForm_one_eq_norm_sq]
end RMT
