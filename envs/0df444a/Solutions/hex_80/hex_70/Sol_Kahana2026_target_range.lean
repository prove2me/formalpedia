-- Prove2me | solution 1 for Kahana2026.target_range
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:26:55.824073+00:00
-- url     : https://prove2.me/submissions/6a001b98-f490-4469-89bd-2190aa63be30

import Definitions.hex_c4.hex_d7.Def_Kahana2026_Defs
import Mathlib
namespace Kahana2026

open Finset

theorem _root_.solution {I : Type} [Fintype I] [Nonempty I] {m : ℕ} {A : Fin m → Type}
    [∀ t, Fintype (A t)] [∀ t, Nonempty (A t)] (u : I → (t : Fin m) → A t → ℝ)
    (hu : ∀ i t a, 0 ≤ u i t a) (i : I) :
    rrsOf (Fintype.card I) m (rv u i) ≤ tau u i ∧ tau u i ≤ propShare u i := by
  have hpk : ∀ t, 0 ≤ peak u i t := fun t => by
    unfold peak
    exact le_trans (hu i t (Classical.arbitrary _)) (Finset.le_sup' (u i t) (Finset.mem_univ _))
  have hanti : Antitone (rv u i) := by
    intro a b hab
    unfold rv
    have hmono := Tuple.monotone_sort (fun t => - peak u i t)
    by_cases hb : b < m
    · have ha : a < m := lt_of_le_of_lt hab hb
      rw [dif_pos ha, dif_pos hb]
      have := hmono (show (⟨a, ha⟩ : Fin m) ≤ ⟨b, hb⟩ from hab)
      simp only [Function.comp, neg_le_neg_iff] at this
      exact this
    · rw [dif_neg hb]
      split_ifs
      · exact hpk _
      · exact le_rfl
  have hv0 : ∀ j, 0 ≤ rv u i j := by
    intro j; unfold rv; split_ifs
    · exact hpk _
    · exact le_rfl
  have hpre : pre (rv u i) m = ∑ t, peak u i t := by
    unfold pre rv
    rw [Finset.sum_range (fun j => if h : j < m then peak u i (ranking u i ⟨j, h⟩) else 0)]
    simp only [Fin.is_lt, dite_true, Fin.eta]
    exact Equiv.sum_comp (ranking u i) (peak u i)
  have hrrs : rrsOf (Fintype.card I) m (rv u i) ≤ propShare u i := by
    unfold rrsOf propShare
    rw [← hpre]
    set n := Fintype.card I with hn
    set v := rv u i with hvdef
    have hn0 : 0 < n := Fintype.card_pos
    have hblock : ∀ k, (n:ℝ) * v ((k+1)*n - 1) ≤ ∑ j ∈ Finset.Ico (k*n) ((k+1)*n), v j := by
      intro k
      have hle : ∀ j ∈ Finset.Ico (k*n) ((k+1)*n), v ((k+1)*n - 1) ≤ v j := by
        intro j hj; rw [Finset.mem_Ico] at hj; apply hanti; omega
      have hc : (k+1)*n - k*n = n := by rw [add_mul, one_mul, Nat.add_sub_cancel_left]
      calc (n:ℝ) * v ((k+1)*n-1) = ∑ j ∈ Finset.Ico (k*n) ((k+1)*n), v ((k+1)*n-1) := by
            rw [Finset.sum_const, Nat.card_Ico, hc, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hle
    have hsum : ∀ q, ∑ k ∈ range q, ∑ j ∈ Finset.Ico (k*n) ((k+1)*n), v j =
        ∑ j ∈ range (q*n), v j := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Finset.sum_range_succ, ih]
        exact Finset.sum_range_add_sum_Ico _ (Nat.mul_le_mul_right _ (Nat.le_succ q))
    have hle : ∑ j ∈ range (m/n*n), v j ≤ pre v m := by
      unfold pre
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.range_mono (Nat.div_mul_le_self m n)
      · intro j _ _; exact hv0 j
    rw [le_div_iff₀ (by exact_mod_cast hn0)]
    calc (∑ k ∈ range (m/n), v ((k+1)*n-1)) * n
          = ∑ k ∈ range (m/n), (n:ℝ) * v ((k+1)*n-1) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      _ ≤ ∑ k ∈ range (m/n), ∑ j ∈ Finset.Ico (k*n) ((k+1)*n), v j :=
            Finset.sum_le_sum fun k _ => hblock k
      _ = _ := hsum _
      _ ≤ pre v m := hle
  have hP0 : 0 ≤ propShare u i :=
    div_nonneg (Finset.sum_nonneg fun t _ => hpk t) (Nat.cast_nonneg _)
  have hn1 : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  unfold tau targetOf
  refine ⟨?_, ?_⟩
  · split_ifs
    · exact le_rfl
    · exact le_max_left _ _
    · exact le_rfl
  · split_ifs with h1 h2
    · exact hrrs
    · refine max_le hrrs ?_
      refine le_trans (Finset.inf'_le _ (Finset.mem_Icc.2 ⟨h2, le_rfl⟩)) ?_
      have hm2 : (2:ℝ) ≤ m := by exact_mod_cast h2
      unfold ratio
      rw [hpre, div_le_iff₀ (by linarith)]
      have hs : ∑ t, peak u i t = (Fintype.card I : ℝ) * propShare u i := by
        unfold propShare; field_simp
      rw [hs]; nlinarith
    · exact hrrs

end Kahana2026

