-- Prove2me | solution 1 for GlobalTheory.PerfdLat.CycElem.exists_zeta_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:54:08.621462+00:00
-- url     : https://prove2.me/submissions/b5ad5f7c-035e-4733-a64b-fb16deb532bb

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneMemJacobson
import Theorems.hex_27.hex_c9.Thm_GlobalTheory_PerfdLat_CycElem_exists_add_one_pow
import Theorems.hex_42.hex_27.Thm_ReciprocityTheory_PGsh_Ainf_zeta_succ_pow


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
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.CycElem
variable {p : ℕ} [Fact p.Prime] (S : CycPerfd p)
namespace GlobalTheory.PerfdLat.CycElem
theorem _root_.solution (k : ℕ) : ∃ s : S.R, zeta S.ε k - 1 =
    (zeta S.ε (k + 1) - 1) ^ p + p * (zeta S.ε (k + 1) - 1) * ((zeta S.ε (k + 1) - 1) * s + 1) := by
  obtain ⟨s, hs⟩ := exists_add_one_pow (Fact.out : p.Prime) (zeta S.ε (k + 1) - 1)
  rw [sub_add_cancel, zeta_succ_pow] at hs
  exact ⟨s, by linear_combination hs⟩
end GlobalTheory.PerfdLat.CycElem
