-- Prove2me | solution 1 for GlobalTheory.PerfdLat.LieTwist.theta_xiN_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:44:32.907652+00:00
-- url     : https://prove2.me/submissions/12e21872-eeeb-4c27-9faa-94b82e87b33e

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneMemJacobson
import Definitions.hex_3d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LLEquivLieTwist
import Theorems.hex_be.hex_85.Thm_GlobalTheory_PerfdLat_CycElem_theta_xiN_mul
import Theorems.hex_d7.hex_b7.Thm_GlobalTheory_PerfdLat_K_le_succ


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
open CategoryTheory WittVector TensorProduct GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.LieTwist
variable {p : ℕ} [Fact p.Prime] (D : PrismData p) {S : CycPerfd p} {G : PDivGroup p S.R} (c : ConstTate (eps S) G)
namespace GlobalTheory.PerfdLat.LieTwist
theorem _root_.solution (n : ℕ) (x : Fin G.height → S.R) (hx : x ∈ H D c n) :
    fontaineTheta S.R p (xiN S (n + 1)) • x ∈ H D c (n + 1) := by
  obtain ⟨k, hk, h⟩ := (mem_H D c n x).1 hx
  refine (mem_H D c _ _).2 ⟨k, K_le_succ D c _ hk, ?_⟩
  rw [h, smul_smul, mul_comm, CycElem.theta_xiN_mul]
end GlobalTheory.PerfdLat.LieTwist
