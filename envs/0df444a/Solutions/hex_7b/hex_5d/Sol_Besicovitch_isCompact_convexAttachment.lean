-- Prove2me | solution 1 for Besicovitch.isCompact_convexAttachment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:07:37.38977+00:00
-- url     : https://prove2.me/submissions/e142da30-2ec2-4cc6-919b-8920340172b0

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
theorem _root_.solution [CompleteSpace E] {F V : Set E} (hF : IsCompact F) :
    IsCompact (convexAttachment F V) := by
  exact (totallyBounded_convexHull.mpr
    (hF.totallyBounded.subset inter_subset_left)).closure.isCompact_of_isClosed isClosed_closure
end Besicovitch
