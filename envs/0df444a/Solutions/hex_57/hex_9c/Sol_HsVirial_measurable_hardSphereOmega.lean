-- Prove2me | solution 1 for HsVirial.measurable_hardSphereOmega
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:38:07.244247+00:00
-- url     : https://prove2.me/submissions/9486e529-6034-4fab-beed-0e09bcb8814f

import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_42.hex_d1.Def_HardSphereNBC
import Theorems.hex_93.hex_80.Thm_HsVirial_measurable_hardSphereActiveExact_edge
import Theorems.hex_9b.hex_1c.Thm_HsVirial_measurable_finite_bool_comp

set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {k d : Nat} [NeZero k] :
    Measurable
      (fun r : HardSphereConfiguration k d =>
        (mayerKernel (hardSphereActiveExact r) : ℝ)) := by
  have hactive : ∀ e, Measurable
      (fun r : HardSphereConfiguration k d => hardSphereActiveExact r e) :=
    fun e => measurable_hardSphereActiveExact_edge e
  have hkernel : Measurable
      (fun r : HardSphereConfiguration k d =>
        mayerKernel (hardSphereActiveExact r)) :=
    measurable_finite_bool_comp
      (active := fun r : HardSphereConfiguration k d => hardSphereActiveExact r)
      hactive mayerKernel
  exact (measurable_of_countable (fun z : Int => (z : ℝ))).comp hkernel
end HsVirial
