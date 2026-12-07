-- Prove2me | solution 2 for LateralTheory.CohomologicalPurity.Thom.fMap_line
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:09:58.579366+00:00
-- url     : https://prove2.me/submissions/4d7ac358-aa69-4f4e-9b3c-68ce9df66f2f

import Definitions.hex_4b.hex_c5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPBPf
import Definitions.hex_47.hex_77.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPBMapPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
theorem solution (N : ℕ) (E : Spc) : fMap N E ≫ Pj.line N 0 = pullback.snd (cstV N E) (PGL.pr N) ≫ PGL.line N := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
