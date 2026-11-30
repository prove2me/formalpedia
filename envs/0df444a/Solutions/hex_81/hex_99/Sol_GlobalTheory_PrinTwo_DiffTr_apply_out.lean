-- Prove2me | solution 1 for GlobalTheory.PrinTwo.DiffTr.apply_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:30:16.67706+00:00
-- url     : https://prove2.me/submissions/3357d2a3-76fc-4a08-8763-f495363104f9

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_87.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateDifferenceMemSpan
import Theorems.hex_c8.hex_5b.Thm_GlobalTheory_PrinTwo_DiffTr_mem_ballSub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.DiffTr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PrinTwo.DiffTr
theorem _root_.solution (r : kˣ) (Φ : k → ℂ)
    (hr : ∀ x y : k, valuation k y ≤ valuation k (r : k) → Φ (x + y) = Φ x) (x : k) :
    Φ (Quotient.out (QuotientAddGroup.mk x : k ⧸ ballSub r)) = Φ x := by
  have h1 : (QuotientAddGroup.mk (Quotient.out (QuotientAddGroup.mk x : k ⧸ ballSub r)) :
      k ⧸ ballSub r) = QuotientAddGroup.mk x := QuotientAddGroup.out_eq' _
  rw [QuotientAddGroup.eq, mem_ballSub] at h1
  have h4 := hr (Quotient.out (QuotientAddGroup.mk x : k ⧸ ballSub r)) _ h1
  rw [← h4]; congr 1; ring
end GlobalTheory.PrinTwo.DiffTr
