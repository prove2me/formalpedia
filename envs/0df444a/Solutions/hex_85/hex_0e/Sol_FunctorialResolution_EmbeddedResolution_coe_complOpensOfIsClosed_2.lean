-- Prove2me | solution 2 for FunctorialResolution.EmbeddedResolution.coe_complOpensOfIsClosed
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:25:10.461791+00:00
-- url     : https://prove2.me/submissions/a8b3a530-5541-49b6-a6aa-618b467b1d43

import Mathlib
import Definitions.hex_cb.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_ClopenSubscheme
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u
open FunctorialResolution FunctorialResolution.EmbeddedResolution
theorem solution {X : Scheme} (C : X.Opens) (hC : IsClosed (C : Set X)) :
    ((complOpensOfIsClosed C hC : X.Opens) : Set X) = (C : Set X)ᶜ := by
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
