-- Prove2me | solution 1 for GlobalTheory.RootAdjoin.lin_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:54:10.24359+00:00
-- url     : https://prove2.me/submissions/3b2c98c0-62b1-4f89-962a-228e7116b276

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
namespace GlobalTheory.RootAdjoin
theorem _root_.solution (a : Fin r →₀ ℕ) (c : R) : lin n x (monomial a c) = c * wt n x a := by
  have : monomial a c = c • (basisMonomials (Fin r) R a) := by
    simp [coe_basisMonomials, smul_monomial]
  rw [this, map_smul, lin, Module.Basis.constr_basis, smul_eq_mul]
end GlobalTheory.RootAdjoin
