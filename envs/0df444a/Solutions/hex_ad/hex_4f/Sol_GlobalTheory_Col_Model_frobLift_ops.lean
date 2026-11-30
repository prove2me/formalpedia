-- Prove2me | solution 1 for GlobalTheory.Col.Model.frobLift_ops
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:50:59.550148+00:00
-- url     : https://prove2.me/submissions/053bd10c-274a-451f-8f74-5f20b2ff6ee9

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_4a.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FrobLiftWittClosure
import Theorems.hex_65.hex_82.Thm_GlobalTheory_Col_Model_normOp_phi
import Theorems.hex_19.hex_a2.Thm_GlobalTheory_Col_Model_trOp_phi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open GlobalTheory GlobalTheory.Col GlobalTheory.Col.Model
open GlobalTheory.Col
namespace GlobalTheory.Col.Model
theorem _root_.solution {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime] (σ : R ≃+* R) (F : FrobLift R p σ)
    (g : PowerSeries R) : normOp p (phi p hp.out.pos g) = g ^ p ∧ trOp p (phi p hp.out.pos g) = p • g := by
  haveI := F.complete
  exact ⟨normOp_phi p F.prime.not_isUnit g, trOp_phi p F.prime.not_isUnit g⟩
end GlobalTheory.Col.Model
