-- Prove2me | solution 1 for HsVirial.hardSphereTreeParent_dist_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:31:16.932335+00:00
-- url     : https://prove2.me/submissions/018f250e-f634-4a82-94e8-c80d0d90c95d

import Definitions.hex_4c.hex_4d.Def_HardSphereFork
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_ad.hex_08.Def_HardSphereTree

set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k))
    (i : Fin (k - 1)) :
    (hardSphereTreeGraph T).dist 0 (hardSphereTreeParent hT i) + 1 =
      (hardSphereTreeGraph T).dist 0 (hardSphereFreeParticleIndex i) := by
  exact (hardSphereTree_parent_exists hT i).choose_spec.2.2
end HsVirial
