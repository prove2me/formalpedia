-- Prove2me | solution 1 for Formalism.ExponentWindows.E.PolynomialValuationLemmas.basis_of_QQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:01:33.973889+00:00
-- url     : https://prove2.me/submissions/2b575015-613e-4009-80f0-0bfd6d997d37

import Mathlib
import Definitions.hex_1e.hex_fe.Def_Formalism_DistinguishedUnitIdeals_PhiFreeOfBasis
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_6e.hex_68.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_PolynomialEvaluationValuation
import Theorems.hex_72.hex_3d.Thm_Formalism_ExponentWindows_E_Prim_prep
import Theorems.hex_b7.hex_32.Thm_Formalism_ExponentWindows_coe_sum_fin
import Theorems.hex_e8.hex_b3.Thm_Formalism_ExponentWindows_coeff_sum_fin
import Theorems.hex_dd.hex_b0.Thm_Formalism_ExponentWindows_eq_zero_of_forall_pow_dvd
import Theorems.hex_0c.hex_8b.Thm_Formalism_ExponentWindows_eq_zero_of_isDistinguishedAt_mul
import Theorems.hex_e0.hex_e7.Thm_Formalism_ExponentWindows_eq_zero_of_sum_algHom_mul_X_pow
import Theorems.hex_04.hex_fd.Thm_Formalism_ExponentWindows_exists_div_of_isDistinguishedAt
import Theorems.hex_92.hex_57.Thm_Formalism_ExponentWindows_exists_sum_algHom_mul_X_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.PolynomialValuationLemmas
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows.E.PolynomialValuationLemmas
theorem _root_.solution [IsDomain O] [IsDiscreteValuationRing O] {l : O} (hl : ¬ IsUnit l)
    [IsAdicComplete (Ideal.span {l}) O] (φ : PowerSeries O →ₐ[O] PowerSeries O) {d : ℕ}
    (hd1 : 1 ≤ d) (hQ : Prim.QQ l (φ X) d) :
    (∀ a : PowerSeries O, ∃ a' : Fin d → PowerSeries O,
      a = ∑ t : Fin d, X ^ (t : ℕ) * φ (a' t)) ∧
    ∀ a' : Fin d → PowerSeries O, ∑ t : Fin d, X ^ (t : ℕ) * φ (a' t) = 0 → ∀ t, a' t = 0 := by
  obtain ⟨E, u, hm, hdeg, hc, hu, hPe⟩ := Prim.prep hl hQ
  have hI : Ideal.span {l} ≠ ⊤ := Ideal.span_singleton_ne_top hl
  have hE : E.IsDistinguishedAt (Ideal.span {l}) :=
    ⟨⟨fun {i} hi => Ideal.mem_span_singleton.2 (hc i (hdeg ▸ hi))⟩, hm⟩
  have hPnu : ¬ IsUnit (φ X) := by
    intro hunit
    have h1 := isUnit_constantCoeff _ hunit
    have hmem0 : constantCoeff (φ X) ∈ Ideal.span {l} := by
      rw [hPe, map_mul, ← coeff_zero_eq_constantCoeff_apply (E : PowerSeries O),
        Polynomial.coeff_coe]
      exact Ideal.mul_mem_left _ _ (hE.mem (by omega))
    exact hI (Ideal.eq_top_of_isUnit_mem _ hmem0 h1)
  have hP0 : φ X ≠ 0 := by
    intro h0
    rw [hPe] at h0
    have hE0 : (E : PowerSeries O) = 0 := (hu.mul_right_eq_zero).mp h0
    rw [Polynomial.coe_eq_zero_iff] at hE0
    exact hE.monic.ne_zero hE0
  have hdiv : ∀ F : PowerSeries O, ∃ (q : PowerSeries O) (r : Polynomial O),
      r.degree < d ∧ F = φ X * q + r := by
    intro F
    obtain ⟨q, r, hr, hF⟩ := exists_div_of_isDistinguishedAt hI hE F
    refine ⟨↑hu.unit⁻¹ * q, r, by rwa [hdeg] at hr, ?_⟩
    have hinv : u * ↑hu.unit⁻¹ = 1 := hu.mul_val_inv
    rw [hPe]
    linear_combination hF - ((E : PowerSeries O) * q) * hinv
  have huniq : ∀ (a : Fin d → O) (q : PowerSeries O),
      ∑ i, C (a i) * X ^ (i : ℕ) = φ X * q → ∀ i, a i = 0 := by
    intro a q hq j
    have hr : (∑ i : Fin d, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ) : Polynomial O).degree
        < E.natDegree := by rw [hdeg]; exact Polynomial.degree_sum_fin_lt a
    have h0 := eq_zero_of_isDistinguishedAt_mul hI hE (q := u * q) hr (by
      rw [coe_sum_fin, hq, hPe]
      ring)
    have := coeff_sum_fin a j
    rw [h0, Polynomial.coeff_zero] at this
    exact this.symm
  have hkrull : ∀ x : PowerSeries O, (∀ N : ℕ, φ X ^ N ∣ x) → x = 0 :=
    fun x hx => eq_zero_of_forall_pow_dvd hPnu hx
  constructor
  · intro a
    obtain ⟨α, hα⟩ := exists_sum_algHom_mul_X_pow φ d hdiv hkrull a
    exact ⟨α, hα.trans (Finset.sum_congr rfl fun t _ => mul_comm _ _)⟩
  · intro a' h t
    have h' : ∑ i, φ (a' i) * X ^ (i : ℕ) = 0 := by
      rw [← h]
      exact Finset.sum_congr rfl fun t _ => mul_comm _ _
    ext m
    rw [map_zero]
    exact eq_zero_of_sum_algHom_mul_X_pow φ d huniq hP0 m a' h' t
end Formalism.ExponentWindows.E.PolynomialValuationLemmas
