-- Prove2me | solution 1 for GlobalTheory.PerfdLat.CycElem.associated_theta_xiN_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:48:38.984601+00:00
-- url     : https://prove2.me/submissions/9907f247-99f4-472b-9d69-3c5f3473313b

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneMemJacobson
import Theorems.hex_c3.hex_f2.Thm_GlobalTheory_PerfdLat_CycElem_associated_zeta_one
import Theorems.hex_14.hex_bd.Thm_GlobalTheory_PerfdLat_CycElem_associated_zeta_pow
import Theorems.hex_7e.hex_28.Thm_GlobalTheory_PerfdLat_CycElem_associated_theta_xiN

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
theorem _root_.solution (n : ℕ) :
    Associated (fontaineTheta S.R p (xiN S (n + 1)) ^ p ^ (n + 1)) (p : S.R) := by
  refine (associated_theta_xiN S n).pow_pow.trans ?_
  rw [← pow_mul, mul_comm, pow_mul]
  exact (associated_zeta_pow S (n + 1)).pow_pow.trans (associated_zeta_one S)
end GlobalTheory.PerfdLat.CycElem
