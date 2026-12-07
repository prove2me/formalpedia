-- Prove2me | solution 2 for LateralTheory.CohomologicalPurity.Hz.evalMapHom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:27:55.916493+00:00
-- url     : https://prove2.me/submissions/b2c81087-e60c-48b9-b051-0b8c2be9262a

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_8b.hex_1c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafColHensPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Polynomial
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz
theorem solution {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (p : R[X]) (x : R) :
    (p.map f).eval (f x) = f (p.eval x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
