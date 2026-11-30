-- Prove2me | solution 1 for GlobalTheory.JointHarm.pderiv_eq_zero_of_colOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:02:22.752361+00:00
-- url     : https://prove2.me/submissions/f1230477-b33e-4aea-91ed-55129afe9b60

import Mathlib
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
import Definitions.hex_bb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PderivEqZeroOfColOp
import Theorems.hex_9c.hex_43.Thm_GlobalTheory_JointHarm_colOp_eq_smul_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
variable {σ : Type} {k l n : ℕ}
namespace GlobalTheory.JointHarm
theorem _root_.solution {I J : Type} [Fintype I] (z : I × J → σ) (t : J)
    {P : MvPolynomial σ ℂ} (h : colOp ℂ z t t P = ((0 : ℕ) : ℂ) • P) (i : I) :
    pderiv (z (i, t)) P = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun hv => ?_
  obtain ⟨m, hm, hv⟩ := (mem_vars_iff_mem_support _).1 hv
  have := (colOp_eq_smul_iff z t P _).1 h m hm
  rw [Nat.cast_inj, Finset.sum_eq_zero_iff] at this
  exact Finsupp.mem_support_iff.1 hv (this i (Finset.mem_univ _))
end GlobalTheory.JointHarm
