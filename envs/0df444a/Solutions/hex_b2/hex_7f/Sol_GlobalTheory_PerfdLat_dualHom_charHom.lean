-- Prove2me | solution 1 for GlobalTheory.PerfdLat.dualHom_charHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:39:34.87906+00:00
-- url     : https://prove2.me/submissions/b30f5413-6254-46cf-b9d9-064dcdcc9c33

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_ab.hex_88.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PadicActionConstInjective
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Theorems.hex_5c.hex_51.Thm_GlobalTheory_PDivGroup_charHom_tateMap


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
namespace GlobalTheory.PerfdLat
theorem _root_.solution (G : PDivGroup p O) (χ : G.dual.Tate) :
    dualHom G (PDivGroup.mu p O) (charHom G χ) = constHom G.dual χ := by
  rw [← LinearEquiv.symm_apply_eq, constHom_symm_apply]
  apply (charHom G).injective
  rw [charHom_tateMap, charHom_constGen, Category.comp_id]
end GlobalTheory.PerfdLat
