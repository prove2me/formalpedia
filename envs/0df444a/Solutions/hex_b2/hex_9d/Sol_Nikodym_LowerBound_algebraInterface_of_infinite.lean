-- Prove2me | solution 1 for Nikodym.LowerBound.algebraInterface_of_infinite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:24:30.783149+00:00
-- url     : https://prove2.me/submissions/ea2ef1c2-319e-4242-aa7d-5ff46f25109b

import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Definitions.hex_63.hex_26.Def_Nikodym_LowerBound_Algebra_BaseChangePrime
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound
import Definitions.hex_b4.hex_18.Def_Nikodym_LowerBound_Algebra_Transfer
import Theorems.hex_0b.hex_01.Thm_Nikodym_LowerBound_minimalPrimes_map_ratFunc
import Theorems.hex_da.hex_8b.Thm_Nikodym_LowerBound_map_sup_span_singleton
import Theorems.hex_79.hex_e9.Thm_Nikodym_LowerBound_sum_minimalPrimes_sup_map_ratFunc
import Theorems.hex_6a.hex_c5.Thm_Nikodym_LowerBound_choose_le_jetDim_of_infinite
import Theorems.hex_d3.hex_53.Thm_Nikodym_LowerBound_coeff_coeffProj
import Theorems.hex_f8.hex_1b.Thm_Nikodym_LowerBound_degree_map
import Theorems.hex_d0.hex_06.Thm_Nikodym_LowerBound_exists_minimalPrimes_le
import Theorems.hex_47.hex_1e.Thm_Nikodym_LowerBound_finite_minimalPrimes_sup
import Theorems.hex_97.hex_f3.Thm_Nikodym_LowerBound_hilbert_map
import Theorems.hex_b3.hex_29.Thm_Nikodym_LowerBound_isPrime_map_ratFunc
import Theorems.hex_0c.hex_f3.Thm_Nikodym_LowerBound_jetDim_map
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
import Theorems.hex_fb.hex_b1.Thm_Nikodym_LowerBound_map_ne_top_iff
import Theorems.hex_bb.hex_0e.Thm_Nikodym_LowerBound_map_pointIdeal
import Theorems.hex_b7.hex_57.Thm_Nikodym_LowerBound_mem_map_iff
import Theorems.hex_91.hex_63.Thm_Nikodym_LowerBound_quotDim_add_one_of_mem_minimalPrimes_sup
import Theorems.hex_fd.hex_8f.Thm_Nikodym_LowerBound_quotDim_map
import Theorems.hex_43.hex_5a.Thm_Nikodym_LowerBound_totalDegree_map
import Theorems.hex_26.hex_04.Thm_P2M_Nikodym_LowerBound_AlgebraInterface_mk__038adf42b3df
attribute [local simp] Nikodym.LowerBound.coeff_coeffProj
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K (RatFunc K)) :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) (RatFunc K))
namespace Nikodym.LowerBound
theorem _root_.solution
    (hA08 : ∀ (I : Ideal (MvPolynomial (Fin d) (RatFunc K))), I.IsPrime → ∀ t : ℕ,
      hilbert I t ≤ degree I * (t + quotDim I).choose (quotDim I))
    (hB03 : ∀ (I : Ideal (MvPolynomial (Fin d) (RatFunc K))), I.IsPrime → 2 ≤ quotDim I →
      ∀ (g : MvPolynomial (Fin d) (RatFunc K)) (T : ℕ), g ∉ I → g.totalDegree ≤ T →
        I ⊔ Ideal.span {g} ≠ ⊤ →
        (∀ J ∈ (I ⊔ Ideal.span {g}).minimalPrimes, 0 < degree J) ∧
        ∑ J ∈ (finite_minimalPrimes_sup (RatFunc K) I g).toFinset, degree J ≤ T * degree I) :
    AlgebraInterface K d := by
  refine AlgebraInterface.mk' ?_ ?_ ?_
  · -- A08
    intro I hI t
    haveI := hI
    have h := hA08 (I.map ι) (isPrime_map_ratFunc I) t
    rwa [hilbert_map, degree_map, quotDim_map] at h
  · -- J02
    intro I hI x hx r hr
    haveI := hI
    haveI := isPrime_map_ratFunc I
    have hx' : I.map ι ≤ pointIdeal (fun i ↦ algebraMap K (RatFunc K) (x i)) := by
      rw [← map_pointIdeal]
      exact Ideal.map_mono hx
    have h := choose_le_jetDim_of_infinite (I.map ι) _ hx' hr
    rwa [jetDim_map I x hr, quotDim_map] at h
  · -- B03
    intro I hI hk g T hg hT hne
    haveI := hI
    haveI := isPrime_map_ratFunc I
    have hmem : ∀ J, J ∈ (finite_minimalPrimes_sup K I g).toFinset ↔
        J ∈ (I ⊔ Ideal.span {g}).minimalPrimes := fun J ↦ Set.Finite.mem_toFinset _
    have hg' : ι g ∉ I.map ι := (mem_map_iff I g).not.mpr hg
    have hT' : (ι g).totalDegree ≤ T := by rwa [totalDegree_map]
    have hne' : I.map ι ⊔ Ideal.span {ι g} ≠ ⊤ := by
      rw [map_sup_span_singleton]
      exact (map_ne_top_iff _).mpr hne
    have hk' : 2 ≤ quotDim (I.map ι) := by rwa [quotDim_map]
    obtain ⟨hpos, hsum⟩ := hB03 (I.map ι) inferInstance hk' (ι g) T hg' hT' hne'
    refine ⟨(finite_minimalPrimes_sup K I g).toFinset, fun J hJ ↦ ((hmem J).mp hJ).1.1,
      fun J hJ ↦ ((hmem J).mp hJ).1.2,
      fun J hJ ↦ quotDim_add_one_of_mem_minimalPrimes_sup hg ((hmem J).mp hJ),
      fun J hJ ↦ ?_, ?_, fun Q hQ hIQ ↦ ?_⟩
    · have h := hpos (J.map ι) (by
        rw [map_sup_span_singleton, minimalPrimes_map_ratFunc]
        exact ⟨J, (hmem J).mp hJ, rfl⟩)
      rwa [degree_map] at h
    · rw [sum_minimalPrimes_sup_map_ratFunc, degree_map] at hsum
      simpa only [degree_map] using hsum
    · haveI := hQ
      obtain ⟨J, hJ, hJQ⟩ := exists_minimalPrimes_le K _ hIQ
      exact ⟨J, (hmem J).mpr hJ, hJQ⟩
end Nikodym.LowerBound
