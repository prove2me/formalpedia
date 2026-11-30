-- Prove2me | solution 1 for Formalism.ExponentWindows.mem_span_of_frobenius_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:39:13.647566+00:00
-- url     : https://prove2.me/submissions/1db3a59b-6573-49df-961b-f0ccabb9d090

import Mathlib
import Definitions.hex_df.hex_09.Def_Formalism_DistinguishedUnitIdeals_UnivPart
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Theorems.hex_96.hex_8e.Thm_Formalism_ExponentWindows_algHom_C
import Theorems.hex_04.hex_fd.Thm_Formalism_ExponentWindows_exists_div_of_isDistinguishedAt
import Theorems.hex_0c.hex_8b.Thm_Formalism_ExponentWindows_eq_zero_of_isDistinguishedAt_mul
import Theorems.hex_b7.hex_32.Thm_Formalism_ExponentWindows_coe_sum_fin
import Theorems.hex_e8.hex_b3.Thm_Formalism_ExponentWindows_coeff_sum_fin
import Theorems.hex_dd.hex_b0.Thm_Formalism_ExponentWindows_eq_zero_of_forall_pow_dvd
import Theorems.hex_92.hex_57.Thm_Formalism_ExponentWindows_exists_sum_algHom_mul_X_pow
import Theorems.hex_e0.hex_e7.Thm_Formalism_ExponentWindows_eq_zero_of_sum_algHom_mul_X_pow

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
theorem _root_.solution : Descent := by
  intro O _ _ _ _ ϖ hϖ φ d hd hU c f g hf
  obtain ⟨u, E, hu, hE, hEd, hP⟩ := hU
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  haveI : IsAdicComplete (Ideal.span {ϖ}) O := by rw [← hmax]; infer_instance
  have hI : Ideal.span {ϖ} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact hϖ.not_isUnit
  obtain ⟨uu, rfl⟩ := hu
  have hdiv : ∀ F : PowerSeries O, ∃ (q : PowerSeries O) (r : Polynomial O),
      r.degree < d ∧ F = φ X * q + r := by
    intro F
    obtain ⟨q, r, hr, hFq⟩ := exists_div_of_isDistinguishedAt hI hE F
    refine ⟨(↑uu⁻¹ : PowerSeries O) * q, r, hEd ▸ hr, ?_⟩
    rw [hP, hFq]
    have : (↑uu : PowerSeries O) * ↑uu⁻¹ = 1 := Units.mul_inv uu
    linear_combination (-(E : PowerSeries O) * q) * this
  have hPnu : ¬ IsUnit (φ X) := by
    intro hunit
    rw [PowerSeries.isUnit_iff_constantCoeff, hP, map_mul] at hunit
    have h2 := (IsUnit.mul_iff.mp hunit).2
    have hmem : PowerSeries.constantCoeff (E : PowerSeries O) ∈ Ideal.span {ϖ} := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
      exact hE.toIsWeaklyEisensteinAt.mem (by omega)
    exact hI (Ideal.eq_top_of_isUnit_mem _ hmem h2)
  have hkrull : ∀ x : PowerSeries O, (∀ N : ℕ, φ X ^ N ∣ x) → x = 0 :=
    fun x hx => eq_zero_of_forall_pow_dvd hPnu hx
  have hP0 : φ X ≠ 0 := by
    rw [hP]
    refine mul_ne_zero uu.ne_zero ?_
    rw [Ne, Polynomial.coe_eq_zero_iff]
    exact hE.monic.ne_zero
  have huniq : ∀ (a : Fin d → O) (q : PowerSeries O),
      ∑ i, C (a i) * X ^ (i : ℕ) = φ X * q → ∀ i, a i = 0 := by
    intro a q hq i
    have hr0 : (∑ i : Fin d, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ) : Polynomial O) = 0 := by
      refine eq_zero_of_isDistinguishedAt_mul hI hE (q := (↑uu : PowerSeries O) * q)
        (hEd ▸ Polynomial.degree_sum_fin_lt a) ?_
      rw [coe_sum_fin, hq, hP]
      ring
    have := coeff_sum_fin a i
    rw [hr0, Polynomial.coeff_zero] at this
    exact this.symm
  obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.mp hf
  obtain ⟨a, ha⟩ := exists_sum_algHom_mul_X_pow φ d hdiv hkrull α
  obtain ⟨b, hb⟩ := exists_sum_algHom_mul_X_pow φ d hdiv hkrull β
  let i0 : Fin d := ⟨0, hd⟩
  let h : Fin d → PowerSeries O := fun i => C c * a i + g * b i - if i = i0 then f else 0
  have e1 : ∑ i, C c * φ (a i) * X ^ (i : ℕ) = C c * α := by
    rw [ha, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, φ g * φ (b i) * X ^ (i : ℕ) = φ g * β := by
    rw [hb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e3 : ∑ i, φ (if i = i0 then f else 0) * X ^ (i : ℕ) = φ f := by
    rw [Finset.sum_eq_single i0]
    · simp [i0]
    · intro j _ hj
      simp [hj]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  have hs : ∑ i, φ (h i) * X ^ (i : ℕ) = 0 := by
    simp only [h, map_sub, map_add, map_mul, algHom_C, sub_mul, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    rw [e1, e2, e3]
    linear_combination hαβ
  have hz := eq_zero_of_sum_algHom_mul_X_pow φ d huniq hP0
  have h0 : h i0 = 0 := by
    ext n
    rw [map_zero]
    exact hz n h hs i0
  simp only [h, if_pos rfl, if_true] at h0
  exact Ideal.mem_span_pair.mpr ⟨a i0, b i0, by linear_combination h0⟩
end Formalism.ExponentWindows
