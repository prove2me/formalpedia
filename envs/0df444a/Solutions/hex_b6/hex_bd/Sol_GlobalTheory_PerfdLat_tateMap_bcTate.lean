-- Prove2me | solution 1 for GlobalTheory.PerfdLat.tateMap_bcTate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:38:10.799594+00:00
-- url     : https://prove2.me/submissions/ac34fe1d-94ed-4054-8df7-1e4cec9e9e25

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
theorem _root_.solution {H : PDivGroup p O} (f : G ⟶ H) (t : G.Tate) :
    tateMap _ _ O' (baseChangeMap O' f) (bcTate O' t) = bcTate O' (tateMap G H O f t) :=
  TateOver.ext (funext fun _ => Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun _ => rfl))
end GlobalTheory.PerfdLat
