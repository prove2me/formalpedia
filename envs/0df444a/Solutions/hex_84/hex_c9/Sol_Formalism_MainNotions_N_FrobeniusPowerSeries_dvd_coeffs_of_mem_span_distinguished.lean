-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.dvd_coeffs_of_mem_span_distinguished
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:49:43.102943+00:00
-- url     : https://prove2.me/submissions/7018d83f-b23a-4fa6-8e2b-a224a256354d

import Definitions.hex_ee.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_MemPairOfMemSingle
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
import Theorems.hex_cf.hex_4f.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContM_dvd_iff_residue
import Theorems.hex_63.hex_56.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContM_order_unit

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
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {Xg : O⟦X⟧} (hX : IsDist Xg) (hD : 1 ≤ wdeg Xg)
    (S : Finset ℕ) (y : ℕ) (hS : ∀ i ∈ S, i < y) (u : ℕ → O⟦X⟧) (hu : ∀ i ∈ S, IsUnit (u i))
    (c : ℕ → O) (h : (∑ i ∈ S, u i * C (c i) * Xg ^ i) ∈ Ideal.span {Xg ^ y, C ϖ}) :
    ∀ i ∈ S, ϖ ∣ c i := by
  classical
  set f := IsLocalRing.residue O with hfdef
  set g := Xg.map f with hgdef
  have hg0 : g ≠ 0 := hX
  have hord : g.order = (wdeg Xg : ℕ∞) := by
    unfold wdeg
    rw [ENat.natCast_toNat]
    exact order_eq_top.not.2 hg0
  have hfϖ : f ϖ = 0 := (ContM_dvd_iff_residue hϖ ϖ).1 dvd_rfl
  rw [Ideal.mem_span_pair] at h
  obtain ⟨a, b, hab⟩ := h
  have himg : (∑ i ∈ S, (u i).map f * C (f (c i)) * g ^ i) = a.map f * g ^ y := by
    have h1 := congrArg (PowerSeries.map f) hab
    simp only [map_add, map_mul, map_pow, map_sum, map_C, hfϖ, map_zero, mul_zero, add_zero] at h1
    exact h1.symm
  intro i hi
  by_contra hnd
  have hT : (S.filter fun i => f (c i) ≠ 0).Nonempty :=
    ⟨i, Finset.mem_filter.2 ⟨hi, fun h0 => hnd ((ContM_dvd_iff_residue hϖ _).2 h0)⟩⟩
  obtain ⟨i₀, hi₀T, hmin⟩ := Finset.exists_min_image _ id hT
  rw [Finset.mem_filter] at hi₀T
  have hlt : i₀ * wdeg Xg < y * wdeg Xg := by nlinarith [hS i₀ hi₀T.1]
  have hL : coeff (i₀ * wdeg Xg) (a.map f * g ^ y) = 0 := by
    apply coeff_of_lt_order
    rw [order_mul, order_pow, hord]
    calc ((i₀ * wdeg Xg : ℕ) : ℕ∞) < ((y * wdeg Xg : ℕ) : ℕ∞) := by exact_mod_cast hlt
      _ = y • (wdeg Xg : ℕ∞) := by
        rw [nsmul_eq_mul]
        push_cast
        rfl
      _ ≤ (a.map f).order + y • (wdeg Xg : ℕ∞) := le_add_self
  have hterm : ∀ i ∈ S, f (c i) ≠ 0 →
      ((u i).map f * C (f (c i)) * g ^ i).order = ((i * wdeg Xg : ℕ) : ℕ∞) := by
    intro i hi hci
    rw [order_mul, order_mul, order_pow, hord, ContM_order_unit ((hu i hi).map (PowerSeries.map f)),
      ContM_order_unit ((isUnit_iff_ne_zero.2 hci).map C), zero_add, zero_add, nsmul_eq_mul]
    push_cast
    rfl
  have hR : coeff (i₀ * wdeg Xg) (∑ i ∈ S, (u i).map f * C (f (c i)) * g ^ i) ≠ 0 := by
    rw [map_sum, Finset.sum_eq_single i₀]
    · have ho := hterm i₀ hi₀T.1 hi₀T.2
      have hne : ((u i₀).map f * C (f (c i₀)) * g ^ i₀) ≠ 0 := by
        intro h0
        rw [h0, order_zero] at ho
        exact ENat.top_ne_natCast _ ho
      have h1 := coeff_order hne
      rwa [ho, ENat.toNat_natCast] at h1
    · intro j hj hne
      by_cases hcj : f (c j) = 0
      · rw [hcj, map_zero, mul_zero, zero_mul, map_zero]
      · apply coeff_of_lt_order
        rw [hterm j hj hcj]
        have hle : i₀ ≤ j := hmin j (Finset.mem_filter.2 ⟨hj, hcj⟩)
        have hlt' : i₀ < j := lt_of_le_of_ne hle (Ne.symm hne)
        have hD' : 1 ≤ wdeg Xg := hD
        exact_mod_cast (by nlinarith : i₀ * wdeg Xg < j * wdeg Xg)
    · intro h0
      exact absurd hi₀T.1 h0
  exact hR (by rw [himg]; exact hL)
end Formalism.MainNotions.N.FrobeniusPowerSeries
