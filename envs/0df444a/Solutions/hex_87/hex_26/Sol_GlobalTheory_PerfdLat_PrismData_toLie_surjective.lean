-- Prove2me | solution 1 for GlobalTheory.PerfdLat.PrismData.toLie_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:38:47.176602+00:00
-- url     : https://prove2.me/submissions/5101fbc3-fe92-4ae1-8afb-4bddf151b929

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
namespace GlobalTheory.PerfdLat
namespace PrismData
theorem _root_.solution (G : PDivGroup p S.R) : Function.Surjective (D.toLie G) := fun x => by
  obtain ⟨m, hm⟩ := D.lie_surjective S G.dual (lieMap G _ G.bidual.hom x)
  refine ⟨m, (congrArg (lieMap _ G G.bidual.inv) hm).trans ?_⟩
  rw [← LinearMap.comp_apply, ← lieMap_comp, Iso.hom_inv_id, lieMap_id, LinearMap.id_apply]
end PrismData
end GlobalTheory.PerfdLat
