-- Prove2me | solution 1 for Formalism.IndefR.Fock.Alg.pt_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:05:32.174855+00:00
-- url     : https://prove2.me/submissions/5c1366db-2157-4abf-afd5-d72e8fc9b929

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle
import Theorems.hex_51.hex_86.Thm_Formalism_IndefR_Fock_Alg_pt_monomial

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
theorem _root_.solution (P : MvPolynomial ι ℂ) :
    pureTensorL aP v P = ∑ α ∈ P.support, P.coeff α • opPow aP α v := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl (fun α _ => pt_monomial α _)
end Formalism.IndefR.Fock.Alg
