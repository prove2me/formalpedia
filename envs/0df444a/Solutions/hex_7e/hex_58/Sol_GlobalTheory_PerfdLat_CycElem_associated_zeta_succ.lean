-- Prove2me | solution 1 for GlobalTheory.PerfdLat.CycElem.associated_zeta_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:10:44.511996+00:00
-- url     : https://prove2.me/submissions/7e6e0b6c-6b15-4dd0-a8bc-04c4b3e0fe82

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneMemJacobson
import Theorems.hex_88.hex_0c.Thm_GlobalTheory_PerfdLat_CycElem_exists_zeta_sub_one
import Theorems.hex_9d.hex_bc.Thm_GlobalTheory_PerfdLat_CycElem_zeta_sub_one_mem_jacobson
import Theorems.hex_27.hex_21.Thm_GlobalTheory_PerfdLat_zeta_one_sub_one_dvd
import Theorems.hex_a6.hex_7b.Thm_GlobalTheory_PerfdLat_zeta_sub_one_dvd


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
theorem _root_.solution (k : ℕ) : Associated ((zeta S.ε (k + 2) - 1) ^ p) (zeta S.ε (k + 1) - 1) := by
  obtain ⟨s, hs⟩ := exists_zeta_sub_one S (k + 1)
  obtain ⟨t, ht⟩ := (zeta_sub_one_dvd S k).trans (zeta_one_sub_one_dvd S)
  have hu := Ideal.mem_jacobson_bot.1 (zeta_sub_one_mem_jacobson S (k + 2))
    (-(t * ((zeta S.ε (k + 2) - 1) * s + 1)))
  have h : (zeta S.ε (k + 2) - 1) ^ p = (zeta S.ε (k + 1) - 1) *
      ((zeta S.ε (k + 2) - 1) * -(t * ((zeta S.ε (k + 2) - 1) * s + 1)) + 1) := by
    rw [ht] at hs
    linear_combination -hs
  rw [h]
  exact associated_mul_unit_left _ _ hu
end GlobalTheory.PerfdLat.CycElem
