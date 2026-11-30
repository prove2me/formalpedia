-- Prove2me | solution 1 for Formalism.IndefR.Fock.Alg.pt_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:45:42.596367+00:00
-- url     : https://prove2.me/submissions/4ed11b55-f935-45be-8fbd-850e66a11f8f

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Datum Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Alg
open Formalism.IndefR.Fock.Sk
variable {ι X : Type} [DecidableEq ι] {Sm : Set (X → ℂ)} {aP aM : ι → (X → ℂ) → (X → ℂ)} {v : X → ℂ}
namespace Formalism.IndefR.Fock.Alg
theorem _root_.solution (k : ι →₀ ℕ) (c : ℂ) :
    pureTensorL aP v (MvPolynomial.monomial k c) = c • opPow aP k v := by
  rw [show MvPolynomial.monomial k c = c • MvPolynomial.monomial k (1 : ℂ) by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul]
  congr 1
  unfold pureTensorL
  have e : MvPolynomial.monomial k (1 : ℂ) = MvPolynomial.basisMonomials ι ℂ k := by
    rw [MvPolynomial.coe_basisMonomials]
  rw [e, (MvPolynomial.basisMonomials ι ℂ).constr_basis]
end Formalism.IndefR.Fock.Alg
