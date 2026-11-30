-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgHe.Frame.prod_eq_partial_fraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:56:00.61676+00:00
-- url     : https://prove2.me/submissions/9c509534-93ba-434b-ab57-0bd7a54e6f6e

import Mathlib
import Definitions.hex_03.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_PfD
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_f1.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFractionDiagonalIdentity
import Theorems.hex_63.hex_47.Thm_GlobalTheory_CompanionTheory_RgHe_Frame_degree_sub_lt_of_nextCoeff_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix PositivityTheory.RgHe.Frame
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgHe GlobalTheory.CompanionTheory.RgHe.Frame
open Polynomial
namespace GlobalTheory.CompanionTheory.RgHe.Frame
theorem _root_.solution {m : ℕ} (d : Fin (m + 1) → ℝ) (d' : Fin m → ℝ)
    (hd' : Function.Injective d') :
    (∏ i, (X - C (d i))) = (X - C (pfX d d')) * (∏ j, (X - C (d' j))) +
      ∑ j, C (pfR d d' j) * ∏ k ∈ univ.erase j, (X - C (d' k)) := by
  have hPm : (∏ i, (X - C (d i)) : ℝ[X]).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hQm : (∏ j, (X - C (d' j)) : ℝ[X]).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hPd : (∏ i, (X - C (d i)) : ℝ[X]).natDegree = m + 1 := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]; simp
  have hQd : (∏ j, (X - C (d' j)) : ℝ[X]).natDegree = m := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]; simp
  have hRm : ((X - C (pfX d d')) * ∏ j, (X - C (d' j)) : ℝ[X]).Monic := (monic_X_sub_C _).mul hQm
  have hRd : ((X - C (pfX d d')) * ∏ j, (X - C (d' j)) : ℝ[X]).natDegree = m + 1 := by
    rw [(monic_X_sub_C _).natDegree_mul hQm, hQd, natDegree_X_sub_C]; omega
  have hn : (∏ i, (X - C (d i)) : ℝ[X]).nextCoeff =
      ((X - C (pfX d d')) * ∏ j, (X - C (d' j)) : ℝ[X]).nextCoeff := by
    rw [(monic_X_sub_C _).nextCoeff_mul hQm, prod_X_sub_C_nextCoeff, prod_X_sub_C_nextCoeff,
      nextCoeff_X_sub_C, pfX]
    ring
  have hD := degree_sub_lt_of_nextCoeff_eq hPm hRm hPd hRd hn
  have hS : (∑ j, C (pfR d d' j) * ∏ k ∈ univ.erase j, (X - C (d' k)) : ℝ[X]).degree
      < (m : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro n hn
    rw [finset_sum_coeff]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [coeff_C_mul]
    have hL : (∏ k ∈ univ.erase j, (X - C (d' k)) : ℝ[X]).natDegree < n := by
      rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
      have hj : (univ.erase j).card + 1 = m := by
        rw [Finset.card_erase_of_mem (mem_univ j)]
        have : 0 < m := j.pos
        simp only [card_univ, Fintype.card_fin]
        omega
      simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one]
      omega
    rw [coeff_eq_zero_of_natDegree_lt hL, mul_zero]
  have hcard : (#(univ : Finset (Fin m)) : ℕ) = m := by simp
  have key := Polynomial.eq_of_degrees_lt_of_eval_index_eq (s := (univ : Finset (Fin m)))
    (v := d') (f := (∏ i, (X - C (d i))) - (X - C (pfX d d')) * ∏ j, (X - C (d' j)))
    (g := ∑ j, C (pfR d d' j) * ∏ k ∈ univ.erase j, (X - C (d' k)))
    hd'.injOn (by rw [hcard]; exact hD) (by rw [hcard]; exact hS) (by
      intro j _
      have hne : ∏ k ∈ univ.erase j, (d' j - d' k) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr fun h => ?_
        exact (Finset.mem_erase.mp hk).1 (hd' h).symm
      have hQ0 : (∏ l, (d' j - d' l)) = 0 :=
        Finset.prod_eq_zero (mem_univ j) (sub_self _)
      have hterm : ∀ l ∈ (univ : Finset (Fin m)), l ≠ j →
          pfR d d' l * ∏ k ∈ univ.erase l, (d' j - d' k) = 0 := by
        intro l _ hl
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hl.symm, mem_univ j⟩) (sub_self _), mul_zero]
      simp only [eval_sub, eval_mul, eval_prod, eval_X, eval_C, eval_finset_sum]
      rw [hQ0, mul_zero, sub_zero, Finset.sum_eq_single_of_mem j (mem_univ j) hterm, pfR,
        div_mul_cancel₀ _ hne])
  rw [← key]
  ring
end GlobalTheory.CompanionTheory.RgHe.Frame
