-- Prove2me | solution 1 for GlobalTheory.PerfdLat.LatticeBaseChange.constHom_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:30:05.524669+00:00
-- url     : https://prove2.me/submissions/c38d148e-f568-4885-b4ce-4bcf3f1f2955

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_5b.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BaseChangeClauseInhabited_ea626e8b773844a4
import Definitions.hex_36.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfThetaPhiInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.LatticeBaseChange
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.PerfdLat.LatticeBaseChange
theorem _root_.solution {O : Type} [CommRing O] {G H : PDivGroup p O} (t : G.Tate) (f : G ⟶ H) :
    constHom G t ≫ f = constHom H (tateMap G H O f t) := by
  rw [← LinearEquiv.symm_apply_eq, constHom_symm_apply, tateMap_comp, tateMap_constHom]
end GlobalTheory.PerfdLat.LatticeBaseChange
