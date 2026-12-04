-- Prove2me | solution 1 for GlobalTheory.PerfdLat.dlog_bcChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:37:47.096272+00:00
-- url     : https://prove2.me/submissions/9bd00658-73c4-4e75-aac2-bca13728e444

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
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O]
variable (O' : Type) [CommRing O'] [Algebra O O'] {G : PDivGroup p O}
namespace GlobalTheory.PerfdLat
theorem _root_.solution (χ : G.dual.Tate) : dlog _ (bcChar O' χ) = (G.toBase O').omega (dlog G χ) :=
  Subtype.ext (funext fun n => by
    rw [dlog_val, charElem_bcChar, SemiHom.omega_val, dlog_val, PDiv.SemiBialgHom.cot_d, toBase_app])
end GlobalTheory.PerfdLat
