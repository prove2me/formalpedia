-- Prove2me | solution 1 for GlobalTheory.PerfdLat.thetaK_eq_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:45:31.363434+00:00
-- url     : https://prove2.me/submissions/9f63ac75-bb9b-41ba-9510-a2008633e16c

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
import Theorems.hex_1d.hex_fe.Thm_GlobalTheory_PerfdLat_mem_K


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector TensorProduct
open GlobalTheory GlobalTheory.PerfdLat
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
variable (D : PrismData p) {S : CycPerfd p} {G : PDivGroup p S.R} (c : ConstTate (eps S) G)
namespace GlobalTheory.PerfdLat
theorem _root_.solution (n : ℕ) : thetaK D c n = LinearMap.range ((piMap (thetaPhiInv S n) _).comp (coord D c)) := by
  ext x
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨m, hm⟩ := (mem_K D c n k).1 hk
    exact ⟨m, funext fun j => (thetaPhiInv_apply S n _).trans (congrArg _ (hm j))⟩
  · rintro ⟨m, rfl⟩
    exact ⟨_, (mem_K D c n _).2 ⟨m, fun _ => rfl⟩, funext fun j => (thetaPhiInv_apply S n _).symm⟩
end GlobalTheory.PerfdLat
