-- Prove2me | solution 1 for GlobalTheory.PerfdLat.LatticeBaseChange.constHom_bcTate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:50:29.17942+00:00
-- url     : https://prove2.me/submissions/e39e7611-c7eb-4524-a501-c70ca9d473c6

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_5b.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BaseChangeClauseInhabited_ea626e8b773844a4
import Definitions.hex_36.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfThetaPhiInv
import Theorems.hex_85.hex_4e.Thm_GlobalTheory_PerfdLat_LatticeBaseChange_constHom_comp
import Theorems.hex_bb.hex_a1.Thm_GlobalTheory_PerfdLat_ConstTate_constHom_comp
import Theorems.hex_b6.hex_bd.Thm_GlobalTheory_PerfdLat_tateMap_bcTate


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
theorem _root_.solution {O : Type} [CommRing O] (O' : Type) [CommRing O'] [Algebra O O'] {G : PDivGroup p O} (t : G.Tate) :
    constHom _ (bcTate O' (constGen p O)) ≫ baseChangeMap O' (constHom G t) = constHom _ (bcTate O' t) := by
  rw [constHom_comp, tateMap_bcTate, tateMap_constHom]
end GlobalTheory.PerfdLat.LatticeBaseChange
