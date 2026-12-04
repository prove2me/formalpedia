-- Prove2me | solution 1 for GlobalTheory.PerfdLat.isSMulRegular_zeta_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:46:39.452155+00:00
-- url     : https://prove2.me/submissions/77145fb0-7b5b-4d37-806b-15b536d34434

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_ab.hex_88.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PadicActionConstInjective
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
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
noncomputable section
open CategoryTheory WittVector Ideal
open GlobalTheory GlobalTheory.PerfdLat
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
attribute [instance] PrismData.projective PrismData.finite
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
variable (S : CycPerfd p)
namespace GlobalTheory.PerfdLat
theorem _root_.solution (n : ℕ) : IsSMulRegular S.R (zeta S.ε (n + 1) - 1) := by
  obtain ⟨a, ha⟩ := (zeta_sub_one_dvd S n).trans (zeta_one_sub_one_dvd S)
  exact IsSMulRegular.of_mul (a := a) (by rw [mul_comm, ← ha]; exact S.reg)
end GlobalTheory.PerfdLat
