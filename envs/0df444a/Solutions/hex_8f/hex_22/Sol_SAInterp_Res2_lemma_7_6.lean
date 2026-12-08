-- Prove2me | solution 1 for SAInterp.Res2.lemma_7_6
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:07:16.15332+00:00
-- url     : https://prove2.me/submissions/276b62e1-9bd1-47ef-afb0-f332e28d9da1

import Mathlib
import Definitions.hex_06.hex_71.Def_SAInterp_Res2_CPLSDist

namespace L76
open SAInterp.Res2 Polynomial
open Classical

theorem count {n : ℕ} (z : Fin n) (A : Finset (Fin n)) (hz : z ∉ A) (k : ℕ) (hk : 1 ≤ k) :
    (((Finset.univ : Finset (Finset (Fin n))).filter fun S => z ∈ S ∧ S.card = k).filter
      (fun S => Disjoint A S)).card = (n - 1 - A.card).choose (k - 1) := by
  have hc : (Finset.univ \ insert z A : Finset (Fin n)).card = n - 1 - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem hz]
    omega
  rw [← hc, ← Finset.card_powersetCard]
  refine Finset.card_bij' (fun S _ => S.erase z) (fun T _ => insert z T) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨⟨hzS, hcard⟩, hd⟩ := hS
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx => ?_, by rw [Finset.card_erase_of_mem hzS, hcard]⟩
    rw [Finset.mem_erase] at hx
    rw [Finset.mem_sdiff, Finset.mem_insert]
    refine ⟨Finset.mem_univ _, ?_⟩
    rintro (h | h)
    · exact hx.1 h
    · exact Finset.disjoint_left.1 hd h hx.2
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    obtain ⟨hsub, hcard⟩ := hT
    have hzT : z ∉ T := fun h => by
      have := hsub h
      simp at this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨Finset.mem_insert_self _ _, by rw [Finset.card_insert_of_notMem hzT, hcard]; omega⟩, ?_⟩
    rw [Finset.disjoint_left]
    intro x hxA hx
    rw [Finset.mem_insert] at hx
    rcases hx with h | h
    · exact hz (h ▸ hxA)
    · have := hsub h
      simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at this
      exact this.2.2 hxA
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.insert_erase hS.1.1
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    have hzT : z ∉ T := fun h => by
      have := hT.1 h
      simp at this
    exact Finset.erase_insert hzT

theorem ratio (m j : ℕ) : ∀ a : ℕ, a ≤ m →
    ((m - a).choose j : ℝ) * ∏ i ∈ Finset.range a, ((m : ℝ) - i) =
      (m.choose j : ℝ) * ∏ i ∈ Finset.range a, ((m : ℝ) - j - i)
  | 0, _ => by simp
  | a + 1, ha => by
    have ih := ratio m j a (by omega)
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have h1 : (m - (a + 1)).choose j * (m - (a + 1) + 1) =
        (m - (a + 1) + 1).choose j * (m - (a + 1) + 1 - j) := Nat.choose_mul_succ_eq _ _
    have e : m - (a + 1) + 1 = m - a := by omega
    rw [e] at h1
    have h2 : ((m - (a + 1)).choose j : ℝ) * ((m : ℝ) - a) =
        ((m - a).choose j : ℝ) * ((m : ℝ) - j - a) := by
      by_cases hj : j ≤ m - a
      · have := congrArg (Nat.cast : ℕ → ℝ) h1
        push_cast [Nat.cast_sub hj, Nat.cast_sub (show a ≤ m by omega)] at this
        linarith
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
        simp
    calc ((m - (a + 1)).choose j : ℝ) * ((∏ i ∈ Finset.range a, ((m : ℝ) - i)) * ((m : ℝ) - a))
        = (((m - (a + 1)).choose j : ℝ) * ((m : ℝ) - a)) * ∏ i ∈ Finset.range a, ((m : ℝ) - i) := by
          ring
      _ = (((m - a).choose j : ℝ) * ∏ i ∈ Finset.range a, ((m : ℝ) - i)) * ((m : ℝ) - j - a) := by
          rw [h2]; ring
      _ = _ := by rw [ih]; ring

theorem prodX {n : ℕ} (A S : Finset (Fin n)) :
    ∏ i ∈ A, Xind S i = if Disjoint A S then (1 : ℝ) else 0 := by
  by_cases h : Disjoint A S
  · rw [if_pos h]
    refine Finset.prod_eq_one fun i hi => ?_
    unfold Xind
    rw [if_neg (Finset.disjoint_left.1 h hi)]
  · rw [if_neg h]
    rw [Finset.not_disjoint_iff] at h
    obtain ⟨i, hiA, hiS⟩ := h
    refine Finset.prod_eq_zero hiA ?_
    unfold Xind
    rw [if_pos hiS]

end L76

open SAInterp.Res2 Polynomial in
open Classical in
theorem solution (n : ℕ) (π : LayerPerms n) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (A : Finset (Fin n)) (hA : ∀ i ∈ A, i.val ≠ 0) (hAn : A.card ≤ n) :
    (Qpoly n A.card).eval (k : ℝ) = EDkCond n k (fun S _ _ => ∏ i ∈ A, Xind S i) := by
  have hn : 0 < n := by omega
  set z : Fin n := ⟨0, hn⟩ with hz
  have hzA : z ∉ A := fun h => hA z h rfl
  have hCS : colourlessSets n k =
      (Finset.univ : Finset (Finset (Fin n))).filter fun S => z ∈ S ∧ S.card = k := by
    unfold colourlessSets
    refine Finset.filter_congr fun S _ => ?_
    constructor
    · rintro ⟨⟨i, hi, h0⟩, hc⟩
      have : i = z := Fin.ext h0
      exact ⟨this ▸ hi, hc⟩
    · rintro ⟨h, hc⟩
      exact ⟨⟨z, h, rfl⟩, hc⟩
  have hN : ((colourlessSets n k).card : ℝ) = ((n - 1).choose (k - 1) : ℝ) := by
    have := L76.count z ∅ (Finset.notMem_empty z) k hk1
    rw [Finset.filter_true_of_mem (fun S _ => Finset.disjoint_empty_left S), ← hCS] at this
    rw [this]; simp
  have hM : (∑ S ∈ colourlessSets n k, ∏ i ∈ A, Xind S i) =
      ((n - 1 - A.card).choose (k - 1) : ℝ) := by
    simp only [L76.prodX]
    rw [Finset.sum_boole, hCS, L76.count z A hzA k hk1]
  have ha : A.card ≤ n - 1 := by
    have : A ⊆ Finset.univ.erase z := fun i hi =>
      Finset.mem_erase.2 ⟨fun h => hzA (h ▸ hi), Finset.mem_univ _⟩
    have := Finset.card_le_card this
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hr := L76.ratio (n - 1) (k - 1) A.card ha
  have hcast1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; simp
  have hcast2 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
  rw [hcast1, hcast2] at hr
  have hden : (∏ i ∈ Finset.range A.card, ((n : ℝ) - 1 - i)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have h1 : ((i : ℕ) : ℝ) + 1 ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show i + 1 ≤ n - 1 by omega)
    rw [hcast1] at h1
    intro h0
    linarith
  have hch : (((n - 1).choose (k - 1) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show k - 1 ≤ n - 1 by omega)).ne'
  have hg : (Fintype.card (Fin n → Fin n) : ℝ) ≠ 0 := by
    haveI : Nonempty (Fin n) := ⟨z⟩
    exact_mod_cast Fintype.card_ne_zero
  have he : (Fintype.card (InternalSel n) : ℝ) ≠ 0 := by
    haveI : Nonempty (Fin n) := ⟨z⟩
    exact_mod_cast Fintype.card_ne_zero
  have hnum : (∑ S ∈ colourlessSets n k, ∑ _γ : Fin n → Fin n, ∑ _e : InternalSel n,
      ∏ i ∈ A, Xind S i) = ((n - 1 - A.card).choose (k - 1) : ℝ) *
        (Fintype.card (Fin n → Fin n) : ℝ) * (Fintype.card (InternalSel n) : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hM]
    ring
  unfold EDkCond
  rw [hnum, hN]
  unfold Qpoly
  rw [eval_mul, eval_C, eval_prod]
  simp only [eval_sub, eval_C, eval_X]
  have hprod : ∏ i ∈ Finset.range A.card, ((n : ℝ) - i - k) =
      ∏ i ∈ Finset.range A.card, ((n : ℝ) - 1 - ((k : ℝ) - 1) - i) :=
    Finset.prod_congr rfl fun i _ => by ring
  rw [hprod]
  field_simp
  linarith [hr]
