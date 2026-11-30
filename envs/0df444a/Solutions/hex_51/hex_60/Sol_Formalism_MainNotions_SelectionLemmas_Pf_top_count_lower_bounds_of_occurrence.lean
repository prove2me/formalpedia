-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.top_count_lower_bounds_of_occurrence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:47:03.591819+00:00
-- url     : https://prove2.me/submissions/7f1d8828-3186-43ec-b895-a534eabe8931

import Definitions.hex_59.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_OldestLetterInSegment
import Definitions.hex_c1.hex_2f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TopCountLowerBoundsOfOccurrence
import Theorems.hex_80.hex_15.Thm_Formalism_MainNotions_SelectionLemmas_Pf_Et_le
import Theorems.hex_a8.hex_e4.Thm_Formalism_MainNotions_SelectionLemmas_Pf_a_ge
import Theorems.hex_2a.hex_83.Thm_Formalism_MainNotions_SelectionLemmas_Pf_k_sq_mul_Y_ge_Ns
import Theorems.hex_e9.hex_06.Thm_Formalism_MainNotions_SelectionLemmas_Pf_basics
import Theorems.hex_cf.hex_f1.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_evL
import Theorems.hex_e3.hex_eb.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_late
import Theorems.hex_45.hex_c1.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_letters_bounds
import Theorems.hex_8a.hex_df.Thm_Formalism_MainNotions_SelectionLemmas_Pf_r_le_length
import Theorems.hex_76.hex_12.Thm_Formalism_MainNotions_SelectionLemmas_Pf_row_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open MvPolynomial
namespace Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
section locP_coef_Lsh
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
private theorem late_index_map_mem_letters (hX : X.Hyp p K) (j x : ℤ) (hx : x ∈ X.toLate j) (i : Fin r) :
    X.row j x i ∈ X.F.letters j := by
  have hr0 : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hmem := (mem_late X j x).1 hx
  have hlen := r_le_length hX.valid j x hmem.1 hmem.2
  have hi := i.isLt
  rw [row_eq]
  have h2 : (evL X.F j x).length - r + (i : ℕ) < (evL X.F j x).length := by omega
  rw [List.getD_eq_getElem _ _ h2]
  exact ((mem_evL X.F j x _).1 (List.getElem_mem h2)).1
end locP_coef_Lsh
end Formalism.MainNotions.SelectionLemmas.Pf
end
end

set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (C₀ : ℝ) (hC : 32 ≤ C₀) (hOcc : LeadingLetterInAtMostTwoSegments) : TopCountLowerBounds C₀ := by
  intro p n' r K _ _ _ X hX _ hCk
  have hCk' : 32 ≤ X.Ck := le_trans hC hCk
  have hk := k_sq_mul_Y_ge_Ns hX hCk'
  have ha := a_ge hX
  have B := basics hX
  have hNs : (1:ℝ) ≤ X.Ns := B.Ns1
  have hE0 : (0:ℝ) ≤ X.E₀ := Nat.cast_nonneg _
  have hm0 : (0:ℝ) ≤ X.mStar := Nat.cast_nonneg _
  have ha0 : 0 ≤ X.a := by linarith
  have hE0a : 32 * (X.E₀ : ℝ) ≤ X.a := by linarith
  have hEt40 : ∀ t, (X.Et p K t : ℝ) ≤ X.a / 40 := by
    intro t
    refine (Et_le hOcc hX t).trans ?_
    have hpos : 0 < Dat.k (r := r) K ^ 2 * X.Y := by linarith
    rw [div_le_div_iff₀ hpos (by norm_num)]
    have := mul_le_mul_of_nonneg_left hk ha0
    nlinarith
  have hd : ∀ t ∈ X.F.TT, (X.d t : ℝ) = X.deg t - X.E' t := by
    intro t ht
    have hdeg := (hX.degs t ht).1
    have hE' : (X.E' t : ℝ) ≤ X.E₀ := by exact_mod_cast hX.E'le t ht
    have hle : X.E' t ≤ X.deg t := by
      have : (X.E' t : ℝ) ≤ X.deg t := by linarith
      exact_mod_cast this
    unfold Dat.d
    rw [if_pos ht, Nat.cast_sub hle]
  have hEtd : ∀ t ∈ X.F.TT, X.Et p K t ≤ X.d t := by
    intro t ht
    have hdeg := (hX.degs t ht).1
    have hE' : (X.E' t : ℝ) ≤ X.E₀ := by exact_mod_cast hX.E'le t ht
    have h : (X.Et p K t : ℝ) ≤ X.d t := by
      rw [hd t ht]
      linarith [hEt40 t]
    exact_mod_cast h
  constructor
  · intro t ht
    have hdeg := (hX.degs t ht).1
    have hE' : (X.E' t : ℝ) ≤ X.E₀ := by exact_mod_cast hX.E'le t ht
    unfold Dat.a'
    rw [Nat.cast_sub (hEtd t ht), hd t ht]
    linarith [hEt40 t]
  · intro t
    by_cases ht : t ∈ X.F.TT
    · exact hEtd t ht
    · have h0 : X.Et p K t = 0 := by
        unfold Dat.Et
        apply Finset.sum_eq_zero
        intro j _
        apply Finset.sum_eq_zero
        intro x hx
        apply mul_eq_zero_of_right
        apply Finset.sum_eq_zero
        intro i _
        rw [if_neg]
        intro hpos
        apply ht
        rw [← hpos]
        exact (mem_letters_bounds (late_index_map_mem_letters hX _ x hx i)).2.2
      rw [h0]
      exact Nat.zero_le _
end Formalism.MainNotions.SelectionLemmas.Pf
