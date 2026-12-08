-- Prove2me | solution 3 for HsVirial.hardSpherePosition_free
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:57:35.709336+00:00
-- url     : https://prove2.me/submissions/b45b3696-8847-4870-9834-7ddca9e01e91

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
