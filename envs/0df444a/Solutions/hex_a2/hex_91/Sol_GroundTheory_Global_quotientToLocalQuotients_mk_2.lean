-- Prove2me | solution 2 for GroundTheory.Global.quotientToLocalQuotients_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:22:44.970485+00:00
-- url     : https://prove2.me/submissions/020a75d4-057e-4438-95cb-60ab31059add

import Mathlib
import Definitions.hex_6a.hex_c4.Def_GroundTheory_GlobalFields_ComplexMultiplication_IdeleAction
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_32.hex_26.Def_GroundTheory_GlobalFields_ComplexMultiplication_IdeleActionQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero FractionalIdeal
open scoped NumberField.AdeleRing nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
theorem solution {I : FractionalIdeal (𝓞 K)⁰ K} (hI : I ≠ 0) (x : K) :
    quotientToLocalQuotients hI (Submodule.Quotient.mk x) = toLocalQuotients hI x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
