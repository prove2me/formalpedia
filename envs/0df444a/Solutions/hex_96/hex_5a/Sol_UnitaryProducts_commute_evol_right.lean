-- Prove2me | solution 1 for UnitaryProducts.commute_evol_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:14:20.510587+00:00
-- url     : https://prove2.me/submissions/bbe4fdc0-56a2-43e6-93bb-57fe756b9d42

module
public import Definitions.hex_39.hex_80.Def_UnitaryProducts_Comparison_UnitStepPathDAT
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_cb.hex_8e.Def_UnitaryProducts_Evolution_RoundedTransfer

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set Real UnitaryProducts.Corrector MeasureTheory Complex
open UnitaryProducts
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {P G : 𝕄} (h : Commute P G) (u : ℝ) : Commute P (evol G u) :=
  ((h.smul_right (-I)).smul_right u).exp_right
end UnitaryProducts
