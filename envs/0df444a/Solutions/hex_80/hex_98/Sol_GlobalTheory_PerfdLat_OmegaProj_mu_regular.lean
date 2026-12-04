-- Prove2me | solution 1 for GlobalTheory.PerfdLat.OmegaProj.mu_regular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:54:20.143765+00:00
-- url     : https://prove2.me/submissions/f778f430-0c16-4375-be1a-56352b2d5be8

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
import Definitions.hex_76.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectoidLatticeSurjectiveProjection
import Theorems.hex_c5.hex_50.Thm_GlobalTheory_PerfdLat_OmegaProj_eq_zero_of_theta_phiInv_all
import Theorems.hex_a4.hex_0a.Thm_GlobalTheory_PerfdLat_isSMulRegular_zeta_sub_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.OmegaProj
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.PerfdLat.OmegaProj
theorem _root_.solution (S : CycPerfd p) : IsSMulRegular (Ainf p S.R) (Sandwich.mu S.ε) :=
  IsSMulRegular.of_right_eq_zero_of_smul fun a ha => eq_zero_of_theta_phiInv_all S a fun n => by
    have h : ∀ n, muN S n * (phiInv p S.R)^[n] a = 0 := fun n => by
      induction n with
      | zero => exact ha
      | succ n ih => rw [Function.iterate_succ_apply', ← phiInv_muN, ← map_mul, ih, map_zero]
    have h1 := congrArg (fontaineTheta S.R p) (h (n + 1))
    rw [map_mul, theta_muN, map_zero] at h1
    exact (isSMulRegular_zeta_sub_one S n).right_eq_zero_of_smul h1
end GlobalTheory.PerfdLat.OmegaProj
