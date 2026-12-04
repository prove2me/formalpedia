-- Prove2me | solution 1 for GlobalTheory.PerfdLat.zeta_sub_one_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:38:04.533498+00:00
-- url     : https://prove2.me/submissions/3206c556-fdf7-4481-a41f-cfefbe7963f4

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_ab.hex_88.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PadicActionConstInjective
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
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
noncomputable section
open CategoryTheory WittVector Ideal
open GlobalTheory GlobalTheory.PerfdLat
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
attribute [instance] PrismData.projective PrismData.finite
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
variable (S : CycPerfd p)
namespace GlobalTheory.PerfdLat
theorem _root_.solution (n : ℕ) : zeta S.ε (n + 1) - 1 ∣ zeta S.ε 1 - 1 := by
  induction n with
  | zero => exact dvd_rfl
  | succ n ih => exact (zeta_succ_pow S.ε (n + 1) ▸ sub_one_dvd_pow_sub_one _ p).trans ih
end GlobalTheory.PerfdLat
