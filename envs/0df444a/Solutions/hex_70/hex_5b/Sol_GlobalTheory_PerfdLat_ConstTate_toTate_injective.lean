-- Prove2me | solution 1 for GlobalTheory.PerfdLat.ConstTate.toTate_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:45:13.713235+00:00
-- url     : https://prove2.me/submissions/284b145e-ced7-4afb-8b91-c2deaf30b6f1

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_ab.hex_88.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PadicActionConstInjective
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Theorems.hex_91.hex_0e.Thm_GlobalTheory_PerfdLat_ConstTate_pairing_toTate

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
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O]
open GlobalTheory.PerfdLat.ConstTate
variable {ε : (PDivGroup.mu p O).Tate} {G : PDivGroup p O}
variable (c : ConstTate ε G)
namespace GlobalTheory.PerfdLat.ConstTate
theorem _root_.solution (hε : ∀ a : ℤ_[p], a • ε = 0 → a = 0) : Function.Injective c.toTate :=
  (injective_iff_map_eq_zero _).2 fun x hx => funext fun j => hε _ <| by
    rw [← c.pairing_toTate, hx, map_zero, LinearMap.zero_apply]
end GlobalTheory.PerfdLat.ConstTate
