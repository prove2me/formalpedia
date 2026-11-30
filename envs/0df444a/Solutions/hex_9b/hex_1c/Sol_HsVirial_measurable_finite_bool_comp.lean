-- Prove2me | solution 1 for HsVirial.measurable_finite_bool_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:29:18.300142+00:00
-- url     : https://prove2.me/submissions/dd9a35fe-8391-44e7-8dbe-3c723f105eb3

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
namespace HsVirial
theorem _root_.solution {X E Y : Type*}
    [MeasurableSpace X] [Fintype E] [DecidableEq E]
    [MeasurableSpace Y]
    (active : X → E → Bool)
    (hactive : ∀ e, Measurable (fun x => active x e))
    (g : (E → Bool) → Y) :
    Measurable (fun x => g (active x)) := by
  exact (measurable_of_countable g).comp (measurable_pi_lambda _ hactive)
end HsVirial
