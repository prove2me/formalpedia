-- Prove2me | solution 1 for GlobalTheory.PerfdLat.mem_H_mu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T17:34:33.565801+00:00
-- url     : https://prove2.me/submissions/3e4a7921-f852-47c0-b2fb-12a5ca47b2af

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_ab.hex_88.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PadicActionConstInjective
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff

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
open CategoryTheory WittVector Ideal
open GlobalTheory GlobalTheory.PerfdLat
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
attribute [instance] PrismData.projective PrismData.finite
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
variable (D : PrismData p) {S : CycPerfd p}
variable {G : PDivGroup p S.R} (c : ConstTate (eps S) G)
namespace GlobalTheory.PerfdLat
theorem _root_.solution (n : ℕ) (x : Fin 1 → S.R) :
    x ∈ H D (ConstTate.ofMu (eps S)) n ↔ (zeta S.ε (n + 1) - 1) • x ∈ base S 1 := by
  rw [mem_base]
  refine (mem_H D (ConstTate.ofMu (eps S)) n x).trans ⟨fun ⟨_, _, h⟩ => ⟨_, h⟩, fun ⟨y, h⟩ => ?_⟩
  choose k hk using fun j => S.surj (y j)
  exact ⟨k, by rw [K_mu]; trivial, (congrArg _ (funext hk)).trans h⟩
end GlobalTheory.PerfdLat
