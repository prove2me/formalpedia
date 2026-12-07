-- Prove2me | solution 2 for LateralTheory.E.IdemCoverPf.coord_alg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:29:35.174188+00:00
-- url     : https://prove2.me/submissions/00617c08-da24-45b6-b19e-96bb5b59a919

import Definitions.hex_50.hex_0c.Def_Development_EtaleCohomology_EtaleSheaves_DomCoverPf
import Definitions.hex_84.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_IdemCoverPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory
open LateralTheory LateralTheory.E LateralTheory.E.IdemCoverPf
variable (C : Type) [CommRing C]
variable {C}
theorem solution (c : C) (p : PrimeSpectrum C) :
    ((algebraMap C (D C) c : D C) : P C) p = Ideal.Quotient.mk p.asIdeal c := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
