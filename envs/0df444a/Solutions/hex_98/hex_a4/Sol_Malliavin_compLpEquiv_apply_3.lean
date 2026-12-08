-- Prove2me | solution 3 for Malliavin.compLpEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:38:57.805976+00:00
-- url     : https://prove2.me/submissions/16985c15-8ab3-48aa-ad3d-f501138dccf0

import Definitions.hex_ff.hex_5c.Def_Malliavin_WienerIntegral
import Definitions.hex_c8.hex_96.Def_Malliavin_FubiniLift
import Definitions.hex_5f.hex_10.Def_Malliavin_MalliavinDerivative
import Mathlib.Tactic.Recall
import Definitions.hex_2f.hex_23.Def_Malliavin_TimeDerivative
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace
open Malliavin
variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
theorem solution (e : E ≃ₗᵢ[ℝ] F) (f : Lp E 2 μ) :
    compLpEquiv e f = compLpₗᵢ e.toLinearIsometry f := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold compLpEquiv; try unfold e.toLinearIsometry; first | rfl | simp_all | ring | omega | grind | aesop)
