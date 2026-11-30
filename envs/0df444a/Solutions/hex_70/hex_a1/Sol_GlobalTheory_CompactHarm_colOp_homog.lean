-- Prove2me | solution 1 for GlobalTheory.CompactHarm.colOp_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:05:21.313725+00:00
-- url     : https://prove2.me/submissions/cefb8dfe-f3f6-4f64-b711-01f53ed00bc1

import Mathlib
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop
import Theorems.hex_5c.hex_c6.Thm_GlobalTheory_CompactHarm_polar_homog

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm GlobalTheory.Harm.HighestUnique
open GlobalTheory GlobalTheory.CompactHarm
variable {σ τ : Type} {k l m p q : ℕ}
namespace GlobalTheory.CompactHarm
theorem _root_.solution {I J : Type} [Fintype I] (z : I × J → σ) (i j : J) {d : ℕ}
    {P : MvPolynomial σ ℂ} (h : P ∈ homogeneousSubmodule σ ℂ d) :
    colOp ℂ z i j P ∈ homogeneousSubmodule σ ℂ d := by
  rw [colOp, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun _ _ => polar_homog _ _ h
end GlobalTheory.CompactHarm
