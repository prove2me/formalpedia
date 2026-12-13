-- Prove2me | solution 2 for HsVirial.measurable_finite_bool_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:28:34.958874+00:00
-- url     : https://prove2.me/submissions/29f65b31-f24c-4057-af68-be7328059002

import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_42.hex_d1.Def_HardSphereNBC
set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
theorem solution {X E Y : Type*}
    [MeasurableSpace X] [Fintype E] [DecidableEq E]
    [MeasurableSpace Y]
    (active : X → E → Bool)
    (hactive : ∀ e, Measurable (fun x => active x e))
    (g : (E → Bool) → Y) :
    Measurable (fun x => g (active x)) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold active; first | fun_prop | continuity | measurability | simp_all | aesop)
