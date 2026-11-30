-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.content_X_pow_p1_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:50:22.052835+00:00
-- url     : https://prove2.me/submissions/291385d6-bcd1-4f90-84d6-4247311ba994

import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_da.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FormalSeriesValueAtTwoPointsGenericPoints
import Theorems.hex_41.hex_41.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_dist_X_pow
import Theorems.hex_df.hex_2c.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_addVal_coef
import Theorems.hex_7d.hex_8b.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_coef_ne_zero
import Theorems.hex_38.hex_3d.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_padicValNat_choose_le_logb
import Theorems.hex_e7.hex_2b.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_p1_pow_eq_sum_image_choose_mul_X_pow
import Theorems.hex_34.hex_b0.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_Mprime_cont


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
open Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [hlp : Fact l.Prime] {p1 e u : O⟦X⟧}
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
theorem _root_.solution (hl : (l : O) ∈ IsLocalRing.maximalIdeal O) (hl0 : (l : O) ≠ 0) (he : IsUnit e)
    (hu : IsUnit u) (hp : p1 = C (l : O) * e + u * X ^ l) (B y : ℕ) (hB : 1 ≤ B) :
    cont ϖ ((X : O⟦X⟧) ^ B) (p1 ^ y) ≠ ⊤ ∧
    ((cont ϖ ((X : O⟦X⟧) ^ B) (p1 ^ y)).toNat : ℝ) ≤
      (IsDiscreteValuationRing.addVal O (l : O)).toNat * max 0 ((y : ℝ) - B / l + 2 + Real.logb l y) := by
  set E := (IsDiscreteValuationRing.addVal O (l : O)).toNat
  have hlpos : 0 < l := hlp.out.pos
  obtain ⟨hX, hD⟩ := dist_X_pow (O := O) 1
  rw [pow_one] at hX hD
  have key := Mprime_cont hϖ hX (by rw [hD]) ((Finset.range (y + 1)).image (l * ·))
    (fun j => u ^ (j / l) * e ^ (y - j / l))
    (fun j _ => (hu.pow _).mul (he.pow _))
    (fun j => (y.choose (j / l) : O) * (l : O) ^ (y - j / l))
    (fun j hj => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      rw [Nat.mul_div_cancel_left i hlpos]
      exact coef_ne_zero hl hl0 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) B
  rw [p1_pow_eq_sum_image_choose_mul_X_pow hp y, key]
  set i0 := min y ((B - 1) / l) with hi0
  have hq : l * ((B - 1) / l) ≤ B - 1 := Nat.mul_div_le (B - 1) l
  have hq2 : B ≤ l * ((B - 1) / l + 1) := by
    have h1 := Nat.div_add_mod (B - 1) l
    have h2 := Nat.mod_lt (B - 1) hlpos
    rw [mul_add, mul_one]; omega
  have hmem : l * i0 ∈ ((Finset.range (y + 1)).image (l * ·)).filter (· < B) := by
    rw [Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨i0, Finset.mem_range.mpr (by omega), rfl⟩, ?_⟩
    have : l * i0 ≤ l * ((B - 1) / l) := Nat.mul_le_mul_left l (min_le_right _ _)
    omega
  have hle := iInf₂_le (f := fun j (_ : j ∈ ((Finset.range (y + 1)).image (l * ·)).filter (· < B)) =>
    IsDiscreteValuationRing.addVal O ((y.choose (j / l) : O) * (l : O) ^ (y - j / l))) (l * i0) hmem
  simp only [Nat.mul_div_cancel_left i0 hlpos] at hle
  have hi0y : i0 ≤ y := by omega
  rw [addVal_coef hl hl0 hi0y] at hle
  refine ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle, ?_⟩
  have hnat := ENat.toNat_le_of_le_natCast hle
  refine (Nat.cast_le.mpr hnat).trans ?_
  push_cast
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  by_cases hcase : y ≤ (B - 1) / l
  · have : i0 = y := by omega
    rw [this, Nat.sub_self, Nat.choose_self, padicValNat_one_right]
    simp
  · have hi : i0 = (B - 1) / l := by omega
    refine le_trans ?_ (le_max_right _ _)
    have hv := padicValNat_choose_le_logb (l := l) y i0
    have hsub : ((y - i0 : ℕ) : ℝ) = (y : ℝ) - i0 := by rw [Nat.cast_sub (by omega)]
    have hBl : (B : ℝ) / l ≤ i0 + 1 := by
      rw [div_le_iff₀ (by positivity)]
      have : (B : ℝ) ≤ ((l * ((B - 1) / l + 1) : ℕ) : ℝ) := by exact_mod_cast hq2
      rw [← hi] at this
      push_cast at this; linarith
    push_cast [hsub]
    linarith
end Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
