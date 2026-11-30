-- Prove2me | solution 1 for HsVirial.integrable_hardSphereNBC_indicator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:41:42.450147+00:00
-- url     : https://prove2.me/submissions/fe1e9e94-bb19-4f7b-8156-34e7567e5ef6

import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_42.hex_d1.Def_HardSphereNBC
import Theorems.hex_21.hex_8c.Thm_HsVirial_measurable_hardSphereNBCRegion
import Theorems.hex_ad.hex_e9.Thm_HsVirial_hardSphereNBCRegion_measure_ne_top

set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {k d : Nat} [NeZero k]
    (T : Finset (Sym2 (Fin k))) :
    Integrable
      ((nbcRegion (V := Fin k)
        (hardSphereActiveExact (k := k) (d := d)) T).indicator
        (fun _ : HardSphereConfiguration k d => (1 : ℝ)))
      (volume : Measure (HardSphereConfiguration k d)) := by
  exact (integrableOn_const
    (hardSphereNBCRegion_measure_ne_top T) (by finiteness)).integrable_indicator
      (measurable_hardSphereNBCRegion T)
end HsVirial
