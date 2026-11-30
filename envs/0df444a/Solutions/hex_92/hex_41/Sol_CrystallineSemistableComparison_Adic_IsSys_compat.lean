-- Prove2me | solution 1 for CrystallineSemistableComparison.Adic.IsSys.compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:15:12.325348+00:00
-- url     : https://prove2.me/submissions/db57739b-c6c3-487a-9449-8cf6ffe2aad0

import Mathlib
import Definitions.hex_24.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowNsmulEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory
open CrystallineSemistableComparison CrystallineSemistableComparison.Adic
variable {l : ℕ} [Fact l.Prime] {A : ℕ → Type*} [∀ k, AddCommGroup (A k)] [∀ k, Module ℤ_[l] (A k)]
  {ρ : ∀ m n : ℕ, A m →+ A n} {S : Submodule ℤ_[l] (∀ k, A k)}
open CrystallineSemistableComparison.Adic.IsSys
variable (hA : IsSys l A ρ) (hS : ∀ x, x ∈ S ↔ ∀ k, ρ (k + 1) k (x (k + 1)) = x k)
include hA hS
namespace CrystallineSemistableComparison.Adic.IsSys
theorem _root_.solution {x : ∀ k, A k} (hx : x ∈ S) {m n : ℕ} (h : n ≤ m) : ρ m n (x m) = x n := by
  induction m, h using Nat.le_induction with
  | base => exact hA.id _ _
  | succ m hnm ih => rw [← hA.trans (m + 1) m n _ hnm (Nat.le_succ m), (hS x).1 hx m, ih]
end CrystallineSemistableComparison.Adic.IsSys
