-- Prove2me | solution 2 for LateralTheory.E.LeafTermsPf.etale_chain_complex_degree_zero_incl_proj_eq_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:09:34.219483+00:00
-- url     : https://prove2.me/submissions/8d126d4a-2a57-4020-a07f-1d231852b2ea

import Definitions.hex_c4.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_LeafSSCut
import Definitions.hex_29.hex_f4.Def_Development_EtaleCohomology_EtaleSheaves_LeafTermsPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafTermsPf
variable {R : Type} [CommRing R]
theorem solution (P : PSh) : LateralTheory.E.LeafSSCut.incl0 ((chains R).obj (disc.obj P)) ≫ proj0 P = 𝟙 _ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
