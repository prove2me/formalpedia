-- Prove2me | solution 2 for FunctorialResolution.EmbeddedResolution.pullbackCoord_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:25:11.284359+00:00
-- url     : https://prove2.me/submissions/421ff7ac-fc64-41a9-8a29-6a2f802115cc

import Mathlib
import Definitions.hex_37.hex_dd.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_AffineSpaceCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
theorem solution {k : Type u} [Field k] {Y : Scheme.{u}} {n : Type u}
    (f : Y ⟶ affineSpaceIndexedBy k n) (i : n) :
    pullbackCoord f i = f.appTop (AffineSpace.coord (Spec (CommRingCat.of k)) i) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold pullbackCoord; try unfold f.appTop; try unfold AffineSpace.coord; first | rfl | simp_all | ring | omega | grind | aesop)
