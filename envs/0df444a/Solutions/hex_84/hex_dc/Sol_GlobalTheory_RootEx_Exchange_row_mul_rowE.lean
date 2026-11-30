-- Prove2me | solution 1 for GlobalTheory.RootEx.Exchange.row_mul_rowE
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T21:08:56.863613+00:00
-- url     : https://prove2.me/submissions/162bf6c1-8e4b-47e3-9cd6-88be34f78615

import Mathlib
import Definitions.hex_49.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSum
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_69.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousWittExtendByZero
import Theorems.hex_f2.hex_90.Thm_GlobalTheory_RootEx_Exchange_affPt_mul_rowE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx
noncomputable section
open GlobalTheory GlobalTheory.RootEx GlobalTheory.RootEx.Exchange
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {c : ℕ}
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Fintype n] [DecidableEq n]
namespace GlobalTheory.RootEx.Exchange
theorem _root_.solution (q : Fin c) (u : n' → k) (x₀ : Matrix n n' k)
    (e : {rs : (n ⊕ Fin c) × (n' ⊕ Fin (c + 1)) // Free (q.val + 1) rs} → k) :
    (fun s => (affPt (q.val + 1) x₀ e * (rowE (c + 1) (q.val + 1) u).val) (Sum.inr q) (Sum.inl s)) = u := by
  classical
  funext s
  rw [affPt_mul_rowE]
  simp [mat, basePt, ext0, Free, gRow]
end GlobalTheory.RootEx.Exchange
