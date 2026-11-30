-- Prove2me | solution 1 for CrystallineSemistableComparison.Adic.IsSys.pow_nsmul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:15:14.406685+00:00
-- url     : https://prove2.me/submissions/c69566a4-b3c9-4a59-ba34-8b63ed56502f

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
variable (hA : IsSys l A ρ)
include hA
namespace CrystallineSemistableComparison.Adic.IsSys
theorem _root_.solution {k : ℕ} (x : A k) : l ^ k • x = 0 := by
  have h := hA.smul k ((l : ℤ_[l]) ^ k) x
  have h0 : PadicInt.toZModPow k ((l : ℤ_[l]) ^ k) = 0 := by
    rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self]
  rw [h0, ZMod.val_zero, zero_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at h
  exact h
end CrystallineSemistableComparison.Adic.IsSys
