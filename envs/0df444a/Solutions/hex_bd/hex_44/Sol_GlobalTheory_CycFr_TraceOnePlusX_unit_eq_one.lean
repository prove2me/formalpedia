-- Prove2me | solution 1 for GlobalTheory.CycFr.TraceOnePlusX.unit_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:41:26.83094+00:00
-- url     : https://prove2.me/submissions/261becef-1a72-4788-a8db-03b2a7421013

import Mathlib
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedTraceAndLvlDvd
import Theorems.hex_cc.hex_37.Thm_GlobalTheory_CycFr_TraceOnePlusX_eq_one_of_pow_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.CycFr
open GlobalTheory GlobalTheory.CycFr GlobalTheory.CycFr.TraceOnePlusX
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CycFr.TraceOnePlusX
theorem _root_.solution (hl : l ≠ 2) (u : ℤ_[l]ˣ) (hu : IsOfFinOrder u)
    (h1 : PadicInt.toZMod (u : ℤ_[l]) = 1) : u = 1 := by
  obtain ⟨n, hn, h⟩ := hu.exists_pow_eq_one
  apply Units.ext
  exact eq_one_of_pow_eq_one hl _ n hn.ne' (by rw [← Units.val_pow_eq_pow_val, h]; rfl) h1
end GlobalTheory.CycFr.TraceOnePlusX
