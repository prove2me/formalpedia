-- Prove2me | solution 1 for Formalism.ExponentWindows.unit_constant_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:39:17.143917+00:00
-- url     : https://prove2.me/submissions/1371c81b-46df-476b-86a6-bf8869671b9f

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_53.hex_4d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_DUConst
import Theorems.hex_48.hex_16.Thm_Formalism_ExponentWindows_map_unitDist
import Theorems.hex_e3.hex_02.Thm_Formalism_ExponentWindows_map_prod_unitDist
import Theorems.hex_95.hex_4c.Thm_Formalism_ExponentWindows_mem_span_pow_of_uniformizer_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
namespace Formalism.ExponentWindows
theorem _root_.solution : DUConst := by
  intro O _ _ _ ϖ hϖ ℓ p I b g B y N c a hp hD h
  have hmax : (Ideal.span {ϖ}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hϖ
  have : IsDomain (O ⧸ Ideal.span {ϖ}) := Ideal.Quotient.isDomain _
  by_cases hc : c = 0
  · rw [hc]; exact dvd_zero _
  obtain ⟨v, w, hc'⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc hϖ
  by_contra hy
  have hvy : v < y := by
    by_contra hvy
    apply hy
    rw [hc']
    exact Dvd.dvd.mul_left (pow_dvd_pow ϖ (not_lt.mp hvy)) _
  set P := ∏ s ∈ I, p s ^ b s with hP
  set z := C (w : O) * P - C (ϖ ^ (y - v)) * a with hz
  have hz' : C (ϖ ^ (N + v)) * z ∈ Ideal.span {p g ^ B} := by
    have heq : C (ϖ ^ N) * (C c * P - C (ϖ ^ y) * a) = C (ϖ ^ (N + v)) * z := by
      rw [hz, hc']
      have hy' : y = v + (y - v) := by omega
      conv_lhs => rw [hy']
      simp only [map_mul, map_pow, pow_add]
      ring
    rw [← heq]; exact h
  have hzmem := mem_span_pow_of_uniformizer_mul O ϖ hϖ (ℓ ^ g) (p g) (hp g (Finset.mem_insert_self g I)) B (N + v)
    z hz'
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hzmem
  obtain ⟨U, hU, hUe⟩ := map_prod_unitDist ϖ p (fun s => ℓ ^ s) b I
    (fun s hs => hp s (Finset.mem_insert_of_mem hs))
  obtain ⟨V, -, hVe⟩ := map_unitDist ϖ (ℓ ^ g) (p g) (hp g (Finset.mem_insert_self g I))
  have hmap := congrArg (PowerSeries.map (Ideal.Quotient.mk (Ideal.span {ϖ}))) hq
  have hzero : Ideal.Quotient.mk (Ideal.span {ϖ}) (ϖ ^ (y - v)) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.mpr (dvd_pow_self ϖ (by omega))
  rw [hz, map_sub, map_mul, map_mul, PowerSeries.map_C, PowerSeries.map_C, hzero, map_zero,
    zero_mul, sub_zero, hUe, map_mul, map_pow, hVe, mul_pow, ← pow_mul] at hmap
  have hW : IsUnit (C (Ideal.Quotient.mk (Ideal.span {ϖ}) (w : O)) * U) :=
    ((w.isUnit.map (Ideal.Quotient.mk (Ideal.span {ϖ}))).map C).mul hU
  set D := ∑ s ∈ I, b s * ℓ ^ s
  have hc1 := congrArg (coeff D) hmap
  have hlhs : coeff D (C (Ideal.Quotient.mk (Ideal.span {ϖ}) (w : O)) * (U * X ^ D)) =
      constantCoeff (C (Ideal.Quotient.mk (Ideal.span {ϖ}) (w : O)) * U) := by
    rw [← mul_assoc, coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self,
      coeff_zero_eq_constantCoeff]
  have hrhs : coeff D (V ^ B * X ^ (ℓ ^ g * B) *
      PowerSeries.map (Ideal.Quotient.mk (Ideal.span {ϖ})) q) = 0 := by
    have : V ^ B * X ^ (ℓ ^ g * B) * PowerSeries.map (Ideal.Quotient.mk (Ideal.span {ϖ})) q =
        X ^ (ℓ ^ g * B) * (V ^ B * PowerSeries.map (Ideal.Quotient.mk (Ideal.span {ϖ})) q) := by
      ring
    rw [this, coeff_X_pow_mul', if_neg (by rw [mul_comm]; omega)]
  rw [hlhs, hrhs] at hc1
  exact (isUnit_constantCoeff _ hW).ne_zero hc1
end Formalism.ExponentWindows
