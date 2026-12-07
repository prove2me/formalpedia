-- Prove2me | solution 2 for LateralTheory.CohomologicalPurity.Thom.Pj.tail_line
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:48.049294+00:00
-- url     : https://prove2.me/submissions/d6c7b83b-9592-4a16-a043-8879cb047380

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_97.hex_af.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCutDef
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
theorem solution (d : ℕ) : Pj.tail d ≫ Pj.line d 0 = Pj.line (d + 1) 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
