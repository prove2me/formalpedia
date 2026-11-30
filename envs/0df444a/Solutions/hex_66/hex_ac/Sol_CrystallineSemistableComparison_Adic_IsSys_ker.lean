-- Prove2me | solution 1 for CrystallineSemistableComparison.Adic.IsSys.ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:28:06.675282+00:00
-- url     : https://prove2.me/submissions/5f9ccda5-f754-4730-bed2-9de692e35f60

import Mathlib
import Definitions.hex_24.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowNsmulEqZero
import Theorems.hex_c2.hex_bb.Thm_CrystallineSemistableComparison_Adic_IsSys_exists_sec
import Theorems.hex_92.hex_41.Thm_CrystallineSemistableComparison_Adic_IsSys_compat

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
theorem _root_.solution {x : ∀ k, A k} (hx : x ∈ S) (k : ℕ) (h0 : x k = 0) : ∃ y ∈ S, x = ((l : ℤ_[l]) ^ k) • y := by
  obtain ⟨y, hy, hy'⟩ := hA.exists_sec (fun m w => l ^ k • w = x m)
    (fun m n w h hw => by
      rw [← map_nsmul, hw, hA.compat hS hx h])
    (fun m => by
      obtain ⟨-, w, hw⟩ := hA.bock m k (x (m + k)) (by rw [hA.compat hS hx (Nat.le_add_left k m), h0])
      exact ⟨w, by rw [← hw, hA.compat hS hx (Nat.le_add_right m k)]⟩)
  refine ⟨y, (hS y).2 hy', funext fun m => ?_⟩
  rw [Pi.smul_apply, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hy m]
end CrystallineSemistableComparison.Adic.IsSys
