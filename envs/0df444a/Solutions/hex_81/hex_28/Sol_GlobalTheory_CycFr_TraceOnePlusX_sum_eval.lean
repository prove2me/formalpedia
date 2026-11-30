-- Prove2me | solution 1 for GlobalTheory.CycFr.TraceOnePlusX.sum_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:20:34.392737+00:00
-- url     : https://prove2.me/submissions/0b683ebb-0e4e-4fcf-9c40-ab043062b180

import Mathlib
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedTraceAndLvlDvd
import Theorems.hex_2d.hex_46.Thm_GlobalTheory_CycFr_TraceOnePlusX_pow_sub_one_eq_one
import Theorems.hex_2b.hex_45.Thm_GlobalTheory_CycFr_TraceOnePlusX_sum_pow_eq_zero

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
theorem _root_.solution (D : Finset ℤ_[l]ˣ) (hl : l ≠ 2) (hc : D.card = l - 1)
    (hD : ∀ δ ∈ D, IsOfFinOrder δ) (P : Polynomial ℤ_[l]) (hP : P.natDegree < l)
    (h0 : P.coeff 0 = 0) :
    ∑ δ ∈ D, P.eval (δ : ℤ_[l]) = ((l - 1 : ℕ) : ℤ_[l]) * P.coeff (l - 1) := by
  have hp : l.Prime := Fact.out
  have := hp.two_le
  simp_rw [Polynomial.eval_eq_sum_range' hP]
  rw [Finset.sum_comm, Finset.sum_eq_single (l - 1)]
  · rw [← Finset.mul_sum, mul_comm, Finset.sum_congr rfl (g := fun _ => (1 : ℤ_[l]))]
    · simp [hc]
    · intro δ hδ
      rw [← Units.val_pow_eq_pow_val, pow_sub_one_eq_one hl δ (hD δ hδ)]; rfl
  · intro i hi hne
    rw [← Finset.mul_sum]
    by_cases hi0 : i = 0
    · rw [hi0, h0, zero_mul]
    · rw [sum_pow_eq_zero D hl hc hD i hi0 (by have := Finset.mem_range.1 hi; omega), mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
end GlobalTheory.CycFr.TraceOnePlusX
