-- Prove2me | solution 2 for LateralTheory.CohomologicalPurity.Thom.GeoPf.pt_incl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:54:13.901741+00:00
-- url     : https://prove2.me/submissions/1d9e5f13-bb02-43f5-a052-bbb9cf3a923d

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_67.hex_6e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGeoPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.GeoPf
theorem solution {N : ℕ} {X : Scheme.{0}} (v : Vec N 1 X) :
    Pj.pt v ≫ Pj.incl N = Pj.pt ((Vec.incl N X).obj v) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
