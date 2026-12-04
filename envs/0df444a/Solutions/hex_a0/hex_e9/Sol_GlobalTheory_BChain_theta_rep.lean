-- Prove2me | solution 1 for GlobalTheory.BChain.theta_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:50:42.710699+00:00
-- url     : https://prove2.me/submissions/c36cd3d7-a096-4842-bbf6-dbaa9e763b3f

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_7d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfSquareZeroFrameReflTransGenCyclicChain
import Theorems.hex_40.hex_83.Thm_GlobalTheory_BChain_theta_tau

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
open WittVector Ideal
open GlobalTheory GlobalTheory.BChain
open GlobalTheory.Sandwich GlobalTheory.QLog
variable {p : ℕ} [hp : Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
variable {ε : PreTilt O p} (F : BFrame ε)
  (hker : RingHom.ker (fontaineTheta O p) = span {xi ε})
  (hnzd : ∀ y : Ainf p O, y * xi ε = 0 → y = 0)
  (hμ : fontaineTheta O p (mu ε) = 0)
include hμ
namespace GlobalTheory.BChain
theorem _root_.solution (x y : Ainf p O) : F.θ (F.a x + F.τ * F.a y) = fontaineTheta O p x := by
  rw [map_add, map_mul, theta_tau F hμ, zero_mul, add_zero, F.θ_a]
end GlobalTheory.BChain
