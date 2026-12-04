-- Prove2me | solution 1 for GlobalTheory.PerfdLat.HodgeTateBal.toLie_covMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:51:36.63517+00:00
-- url     : https://prove2.me/submissions/582ca0fd-971a-4901-a7a4-9181c68fb976

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map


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
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.HodgeTateBal
variable {p : ℕ} [Fact p.Prime]
variable (D : PrismData p) {S : CycPerfd p}
namespace GlobalTheory.PerfdLat.HodgeTateBal
theorem _root_.solution (G H : PDivGroup p S.R) (f : G ⟶ H) (m : D.Cov G) :
    D.toLie H (D.covMap G H f m) = lieMap G H f (D.toLie G m) := by
  change lieMap _ H H.bidual.inv (D.lie S H.dual (D.map S H.dual G.dual (dualHom G H f) m)) =
    lieMap G H f (lieMap _ G G.bidual.inv (D.lie S G.dual m))
  rw [D.lie_map, ← LinearMap.comp_apply, ← lieMap_comp, dualHom_dualHom_bidual_inv, lieMap_comp, LinearMap.comp_apply]
end GlobalTheory.PerfdLat.HodgeTateBal
