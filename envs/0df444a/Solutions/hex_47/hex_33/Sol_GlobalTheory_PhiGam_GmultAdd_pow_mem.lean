-- Prove2me | solution 1 for GlobalTheory.PhiGam.GmultAdd.pow_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:00:21.471533+00:00
-- url     : https://prove2.me/submissions/1f9ff615-abb4-44ce-a983-488b7182564f

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_a7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenEigenMultiplicityQuotientAdditiveChain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.GmultAdd
variable {k U : Type} [Field k] [AddCommGroup U] [Module k U]
namespace GlobalTheory.PhiGam.GmultAdd
theorem _root_.solution (N : Module.End k U) (Q : Submodule k U) (hQ : ∀ y ∈ Q, N y ∈ Q) (m : ℕ) :
    ∀ y ∈ Q, (N ^ m) y ∈ Q := by
  induction m with
  | zero => intro y hy; simpa using hy
  | succ m ih => intro y hy; rw [pow_succ', Module.End.mul_apply]; exact hQ _ (ih y hy)
end GlobalTheory.PhiGam.GmultAdd
