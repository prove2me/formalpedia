-- Prove2me | solution 2 for Formalism.MainNotions.TestSideWords.TwistedFiltration.G1.flt_L_mem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:14:59.993691+00:00
-- url     : https://prove2.me/submissions/2da3331f-2e30-4ad1-a343-1b3f7ccf993b

import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
import Definitions.hex_29.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_TwistedMonomialFiltration_TMemLaurentFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords Formalism.MainNotions.TestSideWords.TwistedFiltration Formalism.MainNotions.TestSideWords.TwistedFiltration.G1
open Formalism.MainNotions.G
theorem solution {A : Type*} [CommRing A] {e t : ℤ} {f : LaurentPolynomial A} :
    f ∈ (flt_L A e).F t ↔ ∀ k : ℤ, f.coeff k ≠ 0 → t ≤ e * k := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
