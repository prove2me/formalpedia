-- Prove2me | solution 1 for GlobalTheory.BChain.theta_mu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:27:35.459619+00:00
-- url     : https://prove2.me/submissions/0a7e6a69-6ecc-4772-a6be-3e521c8c11da

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_7d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfSquareZeroFrameReflTransGenCyclicChain
import Theorems.hex_3e.hex_fa.Thm_GlobalTheory_BChain_theta_xi
import Theorems.hex_fa.hex_fd.Thm_GlobalTheory_MemLoc_Model_theta_xi
import Theorems.hex_6e.hex_79.Thm_ReciprocityTheory_PGsh_Ainf_theta_xi
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open WittVector Ideal
open GlobalTheory GlobalTheory.BChain
open GlobalTheory.Sandwich GlobalTheory.QLog
variable {p : ℕ} [hp : Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
variable {ε : PreTilt O p}
  (hker : RingHom.ker (fontaineTheta O p) = span {xi ε})
  (hsurj : Function.Surjective (fontaineTheta O p))
  (hnzd : ∀ y : Ainf p O, y * xi ε = 0 → y = 0)
  (hsat : ∀ a : O, (p : O) * a = 0 → a = 0)
include hker
namespace GlobalTheory.BChain
theorem _root_.solution : fontaineTheta O p (mu ε) = 0 := by
  rw [← xi_mul_nu, map_mul, theta_xi hker, zero_mul]
end GlobalTheory.BChain
