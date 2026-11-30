-- Prove2me | solution 1 for HsVirial.hardSphere_mayerKernel_bridge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:55:56.273349+00:00
-- url     : https://prove2.me/submissions/f07bcd30-c96f-4506-a73d-bacd099093c0

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Theorems.hex_34.hex_f4.Thm_HsVirial_mayerKernel_eq_m

set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder (Sym2 V)]
namespace HsVirial
theorem _root_.solution {k d : Nat}
    [LinearOrder (Sym2 (Fin (k + 1)))]
    (r : AnchoredHSConfiguration k d) :
    mayerKernel (hardSphereActive r) =
      m (overlapGraph (hardSphereActive r)) :=
  mayerKernel_eq_m (hardSphereActive r)
end HsVirial
