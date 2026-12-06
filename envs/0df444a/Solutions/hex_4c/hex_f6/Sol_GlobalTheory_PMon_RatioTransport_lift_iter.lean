-- Prove2me | solution 1 for GlobalTheory.PMon.RatioTransport.lift_iter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:28:04.758328+00:00
-- url     : https://prove2.me/submissions/db2007b1-cc65-4a79-9fe7-1e335485c42c

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_d9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RatioProportionalTarget
import Definitions.hex_ca.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TmSubOneNeZeroPt
import Definitions.hex_23.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RatioIntegral
import Theorems.hex_d6.hex_26.Thm_GlobalTheory_PMon_RatioTransport_lift_phi
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.RatioTransport
open GlobalTheory.PMon.Gauss
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (T : LocTied l P AI)
namespace GlobalTheory.PMon.RatioTransport
theorem _root_.solution {b : P.R.B} {y : Formalism.Per.Acris l}
    (h : T.eB b = algebraMap (Formalism.Per.Acris l) (Formalism.Per.Bcris l) y) (j : ℕ) :
    T.eB (P.φB^[j] b) = algebraMap (Formalism.Per.Acris l) (Formalism.Per.Bcris l) ((φc l)^[j] y) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact lift_phi T ih
end GlobalTheory.PMon.RatioTransport
