-- Prove2me | solution 1 for CrystallineSemistableComparison.Adic.IsSys.map_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:29:49.71365+00:00
-- url     : https://prove2.me/submissions/4579dc28-2158-45dd-9ce9-06ba7e722850

import Mathlib
import Definitions.hex_24.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowNsmulEqZero
import Theorems.hex_0c.hex_4e.Thm_CrystallineSemistableComparison_Adic_IsSys_nsmul_mod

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
theorem _root_.solution {m n : ℕ} (h : n ≤ m) (r : ℤ_[l]) (x : A m) : ρ m n (r • x) = r • ρ m n x := by
  have : NeZero (l ^ m) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  rw [hA.smul m, hA.smul n, map_nsmul, hA.nsmul_mod (PadicInt.toZModPow m r).val]
  congr 1
  rw [← PadicInt.cast_toZModPow n m h r, ZMod.cast_eq_val, ZMod.val_natCast]
end CrystallineSemistableComparison.Adic.IsSys
