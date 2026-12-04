-- Prove2me | solution 1 for GlobalTheory.Cyc.FrobIdeal.phi_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:09:23.548612+00:00
-- url     : https://prove2.me/submissions/fd709279-0681-418d-83f5-3f90738530f0

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_6f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiFreeStatement
import Definitions.hex_34.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XXPowMemOfQQPowMulMemMapPhi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cyc
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.FrobIdeal
namespace GlobalTheory.Cyc.FrobIdeal
theorem _root_.solution (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [Algebra ℤ_[l] O] (ϖ : O)
    (hϖ : ϖ ∣ (l : O)) (N : ℕ) (hN : 1 ≤ N) {y : PowerSeries O}
    (hy : y ∈ Ideal.span {PowerSeries.C ϖ, PowerSeries.X ^ N}) :
    phi l O y ∈ Ideal.span {PowerSeries.C ϖ, PowerSeries.X ^ (N + 1)} := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hy
  obtain ⟨r, hr⟩ := Series.phi_X_mod l O
  obtain ⟨t, ht⟩ := hϖ
  have hC : phi l O (PowerSeries.C ϖ) = PowerSeries.C ϖ := (phi l O).commutes ϖ
  have hl : (l : PowerSeries O) = PowerSeries.C ϖ * PowerSeries.C t := by
    rw [← map_mul, ← ht, map_natCast]
  obtain ⟨d, hd⟩ := sub_dvd_pow_sub_pow (phi l O PowerSeries.X) (PowerSeries.X ^ l) N
  have h2 : 2 ≤ l := (Fact.out : l.Prime).two_le
  obtain ⟨m, hm⟩ : ∃ m, l * N = m + (N + 1) := ⟨l * N - (N + 1), by
    have : 2 * N ≤ l * N := Nat.mul_le_mul_right N h2
    omega⟩
  rw [← pow_mul, hm, pow_add] at hd
  nth_rewrite 2 [hr] at hd
  rw [hl] at hd
  refine Ideal.mem_span_pair.2 ⟨phi l O a + phi l O b * PowerSeries.C t * r * d,
    phi l O b * PowerSeries.X ^ m, ?_⟩
  rw [map_add, map_mul, map_mul, map_pow, hC]
  linear_combination (-(phi l O b)) * hd
end GlobalTheory.Cyc.FrobIdeal
