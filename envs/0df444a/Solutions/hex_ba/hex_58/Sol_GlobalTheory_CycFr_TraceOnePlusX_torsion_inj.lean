-- Prove2me | solution 1 for GlobalTheory.CycFr.TraceOnePlusX.torsion_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:49:57.607917+00:00
-- url     : https://prove2.me/submissions/ecbbdbc3-47ff-42b1-aaa5-620b036eed99

import Mathlib
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedTraceAndLvlDvd
import Theorems.hex_bd.hex_44.Thm_GlobalTheory_CycFr_TraceOnePlusX_unit_eq_one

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
theorem _root_.solution (hl : l ≠ 2) (u v : ℤ_[l]ˣ) (hu : IsOfFinOrder u) (hv : IsOfFinOrder v)
    (h : PadicInt.toZMod (u : ℤ_[l]) = PadicInt.toZMod (v : ℤ_[l])) : u = v := by
  have := unit_eq_one hl (u * v⁻¹) (hu.mul hv.inv) (by
    rw [Units.val_mul, map_mul, h, ← map_mul, ← Units.val_mul, mul_inv_cancel]; simp)
  exact mul_inv_eq_one.1 this
end GlobalTheory.CycFr.TraceOnePlusX
