-- Prove2me | solution 1 for Besicovitch.isClosed_convexAttachment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:22:59.204323+00:00
-- url     : https://prove2.me/submissions/60750bec-c5af-427b-8e35-6c3613f5cdc4

module
public import Definitions.hex_1f.hex_bb.Def_Besicovitch_Rectifiability_BadConvexSets
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Convex.TotallyBounded
public import Definitions.hex_2b.hex_7a.Def_Besicovitch_Rectifiability_ConvexAttachment

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology Set
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Besicovitch
theorem _root_.solution (F V : Set E) :
    IsClosed (convexAttachment F V) :=
  isClosed_closure
end Besicovitch
