-- Prove2me | solution 1 for MathLeanVanishingHorizonBoundaryReg.Internal.volume_diagonal_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T16:21:48.373508+00:00
-- url     : https://prove2.me/submissions/c3c0c787-894c-4597-83cb-8ab7845a9189

import Definitions.hex_59.hex_f9.Def_MathLeanVanishingHorizonBoundaryReg_Interface_Definitions
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Definitions.hex_72.hex_c6.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Foundation_MeasureAndIntegrals

set_option autoImplicit true
open Metric MeasureTheory Set
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal
namespace MathLeanVanishingHorizonBoundaryReg.Internal
theorem _root_.solution {d : ℕ} (params : OperatorParameters d) :
    volume {z : Ambient d × Ambient d | z.1 = z.2} = 0 := by
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp params.dimension_pos
  rw [Measure.volume_eq_prod]
  apply (Measure.measure_prod_null measurableSet_diagonal).2
  filter_upwards with x
  change volume {y | x = y} = 0
  rw [show {y | x = y} = {x} by ext y; simp [eq_comm]]
  exact measure_singleton x
end MathLeanVanishingHorizonBoundaryReg.Internal
