-- Prove2me | solution 3 for GroundTheory.Global.quotientToLocalQuotients_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:13:33.336328+00:00
-- url     : https://prove2.me/submissions/afa0fd00-f7c7-40f7-8604-85a5bd35feff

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold quotientToLocalQuotients; try unfold Submodule.Quotient.mk; try unfold toLocalQuotients; first | rfl | ring | abel | norm_num | simp_all | grind)
