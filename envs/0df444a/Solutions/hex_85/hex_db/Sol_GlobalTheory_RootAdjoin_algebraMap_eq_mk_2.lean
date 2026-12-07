-- Prove2me | solution 2 for GlobalTheory.RootAdjoin.algebraMap_eq_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:43:07.019824+00:00
-- url     : https://prove2.me/submissions/acaa03dd-3b9a-4a71-91c8-461a780f83aa

import Mathlib
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularAdjoinRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open MvPolynomial
open GlobalTheory GlobalTheory.RootAdjoin
variable {R : Type} [CommRing R] {r : ℕ} (n : ℕ) (x : Fin r → R)
theorem solution (z : R) :
    algebraMap R (MvPolynomial (Fin r) R ⧸ rel n x) z = Ideal.Quotient.mk (rel n x) (C z) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
