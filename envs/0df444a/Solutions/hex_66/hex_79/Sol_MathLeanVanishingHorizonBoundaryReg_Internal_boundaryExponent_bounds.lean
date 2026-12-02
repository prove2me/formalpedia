-- Prove2me | solution 1 for MathLeanVanishingHorizonBoundaryReg.Internal.boundaryExponent_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T16:21:23.200735+00:00
-- url     : https://prove2.me/submissions/d5864dab-c627-4633-886b-ddd5980482f7

import Definitions.hex_59.hex_f9.Def_MathLeanVanishingHorizonBoundaryReg_Interface_Definitions
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Definitions.hex_d0.hex_9d.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Foundation_DomainGeometry

set_option autoImplicit true
open Metric MeasureTheory Set Topology
open scoped InnerProductSpace
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal
namespace MathLeanVanishingHorizonBoundaryReg.Internal
theorem _root_.solution {d : ℕ} (params : OperatorParameters d) :
    0 < boundaryExponent params ∧ boundaryExponent params < 1 := by
  change 0 < 2 * params.s - 1 ∧ 2 * params.s - 1 < 1
  constructor <;> linarith [params.half_lt_s, params.s_lt_one]
end MathLeanVanishingHorizonBoundaryReg.Internal
