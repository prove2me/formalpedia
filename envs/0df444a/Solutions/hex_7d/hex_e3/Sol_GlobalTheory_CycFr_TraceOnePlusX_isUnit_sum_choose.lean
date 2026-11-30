-- Prove2me | solution 1 for GlobalTheory.CycFr.TraceOnePlusX.isUnit_sum_choose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:36:49.918691+00:00
-- url     : https://prove2.me/submissions/5e259860-1649-4946-83ae-8c7013d4fbd3

import Mathlib
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedTraceAndLvlDvd
import Theorems.hex_e3.hex_9e.Thm_GlobalTheory_CycFr_TraceOnePlusX_factorial_mul_sum_choose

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
    (hD : ∀ δ ∈ D, IsOfFinOrder δ) : IsUnit (∑ δ ∈ D, Ring.choose (δ : ℤ_[l]) (l - 1)) := by
  have hp : l.Prime := Fact.out
  have := hp.two_le
  have h := factorial_mul_sum_choose D hl hc hD (l - 1) (by omega) (by omega)
  have hm : (descPochhammer ℤ_[l] (l - 1)).coeff (l - 1) = 1 := by
    have := (monic_descPochhammer ℤ_[l] (l - 1)).coeff_natDegree
    rwa [descPochhammer_natDegree] at this
  rw [hm, mul_one] at h
  have hu : IsUnit ((l - 1 : ℕ) : ℤ_[l]) := by
    by_contra hn
    have : ((l - 1 : ℕ) : ℤ_[l]) ∈ IsLocalRing.maximalIdeal ℤ_[l] := hn
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast, ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by omega) this
    omega
  rw [← h] at hu
  exact isUnit_of_mul_isUnit_right hu
end GlobalTheory.CycFr.TraceOnePlusX
