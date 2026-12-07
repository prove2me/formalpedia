-- Prove2me | solution 2 for HsVirial.hardSpherePosition_free
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:28:26.994022+00:00
-- url     : https://prove2.me/submissions/7997c5d8-15fb-46b0-bb94-c0b8c887bc2d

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
theorem solution {k d : Nat} [NeZero k]
    (r : HardSphereConfiguration k d) (i : Fin (k - 1)) :
    hardSpherePosition r (hardSphereFreeParticleIndex i) = r i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
