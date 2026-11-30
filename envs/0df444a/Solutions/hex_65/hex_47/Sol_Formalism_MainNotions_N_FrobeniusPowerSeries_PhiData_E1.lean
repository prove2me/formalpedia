-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.E1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:26:12.379887+00:00
-- url     : https://prove2.me/submissions/72642156-f2f8-454f-8839-e415ec74d6ad

import Definitions.hex_39.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_P2PowMemSpanCUniformizerPowP1PowMulXPow
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Theorems.hex_9d.hex_cb.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_isUnit_eps
import Theorems.hex_66.hex_e7.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_first_partial_unit_eq_exp
import Theorems.hex_0c.hex_5a.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_map_p
import Theorems.hex_70.hex_76.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_isDist_p
import Theorems.hex_63.hex_56.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContM_order_unit
import Theorems.hex_34.hex_b0.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_Mprime_cont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
private theorem addVal_l_eq_eO (hl0 : (l : O) ≠ 0) :
    IsDiscreteValuationRing.addVal O (l : O) = (eO (O := O) l : ℕ∞) := by
  unfold eO
  rw [ENat.coe_toNat]
  rwa [Ne, IsDiscreteValuationRing.addVal_eq_top_iff]
private theorem addVal_natCast_eq_of_l_mem_maximalIdeal (hl : (l : O) ∈ IsLocalRing.maximalIdeal O) (hl0 : (l : O) ≠ 0)
    (n : ℕ) (hn : n ≠ 0) :
    IsDiscreteValuationRing.addVal O (n : O) = ((eO (O := O) l * padicValNat l n : ℕ) : ℕ∞) := by
  have hp : l.Prime := Fact.out
  obtain ⟨v, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn l hp.one_lt.ne'
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero l)
  have hcop : Nat.Coprime l m := (Nat.Prime.coprime_iff_not_dvd hp).2 hm
  have hunit : IsUnit (m : O) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    obtain ⟨a, b, hab⟩ := (Nat.Coprime.isCoprime hcop).map (Int.castRingHom O)
    simp only [eq_intCast, Int.cast_natCast] at hab
    have h1 : (1 : O) ∈ IsLocalRing.maximalIdeal O := by
      rw [← hab]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hl) (Ideal.mul_mem_left _ _ hmem)
    exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  push_cast
  rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_pow,
    IsDiscreteValuationRing.addVal_eq_zero_iff.2 hunit, addVal_l_eq_eO hϖ hl0,
    padicValNat.mul (pow_ne_zero _ hp.ne_zero) hm0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hm]
  simp [nsmul_eq_mul, mul_comm]
private theorem natCast_ne_zero_of_l_mem_maximalIdeal (hl : (l : O) ∈ IsLocalRing.maximalIdeal O) (hl0 : (l : O) ≠ 0)
    (n : ℕ) (hn : n ≠ 0) : (n : O) ≠ 0 := by
  intro h
  have h2 := addVal_natCast_eq_of_l_mem_maximalIdeal hϖ hl hl0 n hn
  rw [h, IsDiscreteValuationRing.addVal_zero] at h2
  exact ENat.top_ne_coe _ h2
private theorem one_le_wdeg_p_one : 1 ≤ wdeg (P.p 1) := by
  obtain ⟨w, hw, h⟩ := P.map_p 1
  unfold wdeg
  rw [h, order_mul, ContM_order_unit hw, order_X_pow]
  simpa using (Fact.out : l.Prime).one_lt.le
end Formalism.MainNotions.N.FrobeniusPowerSeries
end

set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace PhiData
theorem _root_.solution (a y : ℕ) (hy : 1 ≤ y) :
    cont ϖ (P.p 1 ^ y) ((X : O⟦X⟧) ^ (l * a)) =
      ⨅ i ∈ Finset.range (min a (y - 1) + 1),
        ((eO (O := O) l * (a - i + padicValNat l (a.choose i)) : ℕ) : ℕ∞) := by
  have hlp : 0 < l := (Fact.out : l.Prime).pos
  set V : O⟦X⟧ := ↑P.hu.unit⁻¹ with hVdef
  have hVU : V * P.u = 1 := P.hu.val_inv_mul
  have hV : IsUnit V := (P.hu.unit⁻¹).isUnit
  set W : O⟦X⟧ := -(V * P.eps) with hWdef
  have hW : IsUnit W := (hV.mul P.isUnit_eps).neg
  have hXl : (X : O⟦X⟧) ^ l = V * P.p 1 + W * C (l : O) := by
    rw [P.first_partial_unit_eq_exp, hWdef]
    linear_combination (-(X : O⟦X⟧) ^ l) * hVU
  set uu : ℕ → O⟦X⟧ := fun i => V ^ i * W ^ (a - i) with huu
  set cc : ℕ → O := fun i => (a.choose i : O) * (l : O) ^ (a - i) with hcc
  have hexp : (X : O⟦X⟧) ^ (l * a) =
      ∑ i ∈ Finset.range (a + 1), uu i * C (cc i) * P.p 1 ^ i := by
    rw [pow_mul, hXl, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [huu, hcc, map_mul, map_pow, map_natCast]
    ring
  have hu : ∀ i ∈ Finset.range (a + 1), IsUnit (uu i) :=
    fun i _ => (hV.pow _).mul (hW.pow _)
  have hc : ∀ i ∈ Finset.range (a + 1), cc i ≠ 0 := by
    intro i hi
    have hia : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact mul_ne_zero (natCast_ne_zero_of_l_mem_maximalIdeal hϖ P.hl P.hl0 _ (Nat.choose_pos hia).ne') (pow_ne_zero _ P.hl0)
  rw [hexp, Mprime_cont hϖ (P.isDist_p 1) (one_le_wdeg_p_one P hϖ) _ uu hu cc hc y]
  have hset : (Finset.range (a + 1)).filter (fun x => x < y) =
      Finset.range (min a (y - 1) + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hset]
  refine iInf_congr fun i => iInf_congr fun hi => ?_
  have hia : i ≤ a := by
    have := Finset.mem_range.mp hi
    omega
  simp only [hcc]
  rw [IsDiscreteValuationRing.addVal_mul, addVal_natCast_eq_of_l_mem_maximalIdeal hϖ P.hl P.hl0 _ (Nat.choose_pos hia).ne',
    IsDiscreteValuationRing.addVal_pow, addVal_l_eq_eO hϖ P.hl0]
  push_cast
  simp only [nsmul_eq_mul]
  push_cast [hia]
  ring
end PhiData
end Formalism.MainNotions.N.FrobeniusPowerSeries
