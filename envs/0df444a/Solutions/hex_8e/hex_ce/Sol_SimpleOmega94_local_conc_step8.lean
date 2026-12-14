-- Prove2me | solution 1 for SimpleOmega94.local_conc_step8
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T22:00:15.462231+00:00
-- url     : https://prove2.me/submissions/d7643c51-8d43-48d0-be06-e443031a62e2

import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Theorems.hex_17.hex_b2.Thm_SimpleOmega94_lambda_dim_growth
import Theorems.hex_e9.hex_c6.Thm_SimpleOmega94_cauchy_cluster_fusion
import Theorems.hex_1b.hex_b9.Thm_SimpleOmega94_local_conc_step1
import Theorems.hex_02.hex_ce.Thm_SimpleOmega94_local_conc_step3
import Theorems.hex_9d.hex_c0.Thm_SimpleOmega94_local_conc_step7
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.PowerSeries.Basic

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94.LocalConcStep8

/-! ### Section 1 (Part 8a.1): `e' < g → twoPt e' g 0 ∅ x b = 0` -/

/-- Alternating binomial finite-difference sum
`Δ q m a = ∑_{n=0}^q (-1)^n C(q, n) C(m + n + a, m)`. -/
private def p8_delta (q m a : ℕ) : ℚ :=
  ∑ n ∈ Finset.range (q + 1),
    (-1 : ℚ) ^ n * (Nat.choose q n : ℚ) * (Nat.choose (m + n + a) m : ℚ)

private lemma p8_delta_succ (q m a : ℕ) :
    p8_delta (q + 1) m a = p8_delta q m a - p8_delta q m (a + 1) := by
  unfold p8_delta
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, one_mul, Nat.add_zero]
  have hsplit : ∀ n ∈ Finset.range (q + 1),
      (-1 : ℚ) ^ (n + 1) * (Nat.choose (q + 1) (n + 1) : ℚ) * (Nat.choose (m + (n + 1) + a) m : ℚ) =
      (-1 : ℚ) ^ (n + 1) * (Nat.choose q (n + 1) : ℚ) * (Nat.choose (m + (n + 1) + a) m : ℚ) -
      (-1 : ℚ) ^ n * (Nat.choose q n : ℚ) * (Nat.choose (m + n + (a + 1)) m : ℚ) := by
    intro n _
    rw [Nat.choose_succ_succ q n, Nat.cast_add]
    have hidx : m + (n + 1) + a = m + n + (a + 1) := by omega
    rw [hidx, pow_succ]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
  have h1 : (∑ n ∈ Finset.range (q + 1),
      (-1 : ℚ) ^ (n + 1) * (Nat.choose q (n + 1) : ℚ) * (Nat.choose (m + (n + 1) + a) m : ℚ)) +
      (Nat.choose (m + a) m : ℚ) =
      ∑ n ∈ Finset.range (q + 1),
        (-1 : ℚ) ^ n * (Nat.choose q n : ℚ) * (Nat.choose (m + n + a) m : ℚ) := by
    have hrhs : (∑ n ∈ Finset.range (q + 1),
        (-1 : ℚ) ^ n * (Nat.choose q n : ℚ) * (Nat.choose (m + n + a) m : ℚ)) =
        (∑ n ∈ Finset.range q,
          (-1 : ℚ) ^ (n + 1) * (Nat.choose q (n + 1) : ℚ) * (Nat.choose (m + (n + 1) + a) m : ℚ)) +
        (Nat.choose (m + a) m : ℚ) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, one_mul, Nat.add_zero]
    rw [hrhs, Finset.sum_range_succ]
    have hq0 : Nat.choose q (q + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp only [hq0, Nat.cast_zero, mul_zero, zero_mul, add_zero]
  linarith

private lemma p8_delta_zero_m (q a : ℕ) : p8_delta (q + 1) 0 a = 0 := by
  rw [p8_delta_succ]
  unfold p8_delta
  simp

private lemma p8_delta_succ_succ (q m a : ℕ) :
    p8_delta (q + 1) (m + 1) a = - p8_delta q m (a + 1) := by
  rw [p8_delta_succ]
  unfold p8_delta
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hidx1 : m + 1 + n + (a + 1) = (m + n + (a + 1)) + 1 := by omega
  have hidx2 : m + 1 + n + a = m + n + (a + 1) := by omega
  rw [hidx1, Nat.choose_succ_succ, hidx2, Nat.cast_add]
  ring

private lemma p8_delta_lt (q : ℕ) : ∀ m a : ℕ, m < q → p8_delta q m a = 0 := by
  induction q with
  | zero => intro m _ hlt; omega
  | succ q ih =>
    intro m a hlt
    cases m with
    | zero => exact p8_delta_zero_m q a
    | succ m =>
      rw [p8_delta_succ_succ, ih m (a + 1) (by omega), neg_zero]

private lemma p8_delta_diag (q : ℕ) : ∀ a : ℕ, p8_delta q q a = (-1 : ℚ) ^ q := by
  induction q with
  | zero => intro a; simp [p8_delta]
  | succ q ih =>
    intro a
    rw [p8_delta_succ_succ, ih (a + 1), pow_succ]; ring

/-- Exact pairing matrix `M_tri` obtained by applying `R_inv` to the `1`-side of `cauchyPairEntry ![0, 1]`. -/
private def p8_Mtri (u v : Fin 2 × ℕ) : ℚ :=
  if u.1 = v.1 then 0
  else if u.1 = 0 then - p8_delta v.2 u.2 0
  else p8_delta u.2 v.2 0

private lemma p8_Mtri_skew (u v : Fin 2 × ℕ) : p8_Mtri v u = - p8_Mtri u v := by
  unfold p8_Mtri
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
  fin_cases u1 <;> fin_cases v1 <;> simp

private lemma p8_Mtri_lt_zero (q m : ℕ) (hlt : m < q) :
    p8_Mtri (1, q) (0, m) = 0 := by
  simp [p8_Mtri, p8_delta_lt q m 0 hlt]

private lemma p8_Mtri_diag (q : ℕ) :
    p8_Mtri (1, q) (0, q) = (-1 : ℚ) ^ q := by
  simp [p8_Mtri, p8_delta_diag q 0]

private lemma p8_list_sum_eraseIdx (l : List ℕ) (j : Fin l.length) :
    (l.eraseIdx j.1).sum + l.get j = l.sum := by
  induction l with
  | nil => exact Fin.elim0 j
  | cons a rest ih =>
    cases j using Fin.cases with
    | zero => simp [add_comm]
    | succ j' =>
      simp only [Fin.val_succ, List.eraseIdx_cons_succ, List.sum_cons, List.get_eq_getElem, List.getElem_cons_succ]
      have h := ih j'
      simp only [List.get_eq_getElem] at h
      omega

private lemma p8_list_map_eraseIdx {α β : Type} (f : α → β) (l : List α) (k : ℕ) :
    (l.map f).eraseIdx k = (l.eraseIdx k).map f := by
  induction l generalizing k with
  | nil => simp
  | cons a rest ih =>
    cases k with
    | zero => simp
    | succ k' => simp [ih k']

private lemma p8_pfaff_map {K α β : Type} [CommRing K] (M : β → β → K) (f : α → β) (l : List α) :
    pfaffianList M (l.map f) = pfaffianList (fun x y => M (f x) (f y)) l := by
  suffices ∀ n : ℕ, ∀ l' : List α, l'.length = n →
      pfaffianList M (l'.map f) = pfaffianList (fun x y => M (f x) (f y)) l' by
    exact this l.length l rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l' hl'
    match l' with
    | [] => simp [pfaffianList]
    | [a] => simp [pfaffianList]
    | a :: b :: rest =>
      let tail := b :: rest
      have hlen : (f b :: rest.map f).length = tail.length := by simp [tail]
      simp only [List.map_cons, pfaffianList]
      refine Finset.sum_nbij
        (fun j : Fin (f b :: rest.map f).length => (⟨j.1, hlen ▸ j.2⟩ : Fin tail.length))
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg (Fin.val (n := tail.length)) h))
        (fun j _ => ⟨⟨j.1, hlen.symm ▸ j.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j _ => ?_)
      have hget : (f b :: rest.map f).get j = f (tail.get ⟨j.1, hlen ▸ j.2⟩) := by
        change (tail.map f).get ⟨j.1, by simpa [tail] using j.2⟩ = _
        simp [List.get_eq_getElem]
      have herase : (f b :: rest.map f).eraseIdx j.1 = (tail.eraseIdx j.1).map f :=
        p8_list_map_eraseIdx f tail j.1
      rw [hget, herase]
      congr 1
      exact ih _ (by
        have hlt : j.1 < tail.length := hlen ▸ j.2
        rw [List.length_eraseIdx_of_lt hlt]
        simp only [List.length_cons, tail] at hl' ⊢; omega) _ rfl

private lemma p8_pfaff_Mtri_gt :
    ∀ (l₁ l₀ : List ℕ),
      (l₁.map fun q => 2 * q + 1).sum > (l₀.map fun m => 2 * m + 1).sum →
      pfaffianList p8_Mtri (l₁.map (fun q => ((1 : Fin 2), q)) ++ l₀.map (fun m => ((0 : Fin 2), m))) = 0 := by
  intro l₁
  induction l₁ with
  | nil => intro l₀ hgt; simp at hgt
  | cons q rest₁ ih =>
    intro l₀ hgt
    cases htail : (rest₁.map (fun r => ((1 : Fin 2), r)) ++ l₀.map (fun m => ((0 : Fin 2), m))) with
    | nil =>
      simp only [List.map_cons, List.cons_append, htail, pfaffianList]
    | cons hd tl =>
      simp only [List.map_cons, List.cons_append]
      rw [htail]
      unfold pfaffianList
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hlt_len : j.1 < rest₁.length
      · have hget : (hd :: tl).get j = ((1 : Fin 2), rest₁[j.1]) := by
          have h1 : (hd :: tl)[j.1]'j.2 =
              (rest₁.map (fun r => ((1 : Fin 2), r)) ++ l₀.map (fun m => ((0 : Fin 2), m)))[j.1]'(by rw [htail]; exact j.2) :=
            List.getElem_of_eq htail.symm _
          rw [List.get_eq_getElem, h1, List.getElem_append_left (by simp [hlt_len])]
          simp
        rw [hget]
        simp [p8_Mtri]
      · have hj_l0 : j.1 - rest₁.length < l₀.length := by
          have hlen : (hd :: tl).length = rest₁.length + l₀.length := by
            rw [← htail, List.length_append, List.length_map, List.length_map]
          have := j.2; omega
        have hget : (hd :: tl).get j = ((0 : Fin 2), l₀[j.1 - rest₁.length]'hj_l0) := by
          have h1 : (hd :: tl)[j.1]'j.2 =
              (rest₁.map (fun r => ((1 : Fin 2), r)) ++ l₀.map (fun m => ((0 : Fin 2), m)))[j.1]'(by rw [htail]; exact j.2) :=
            List.getElem_of_eq htail.symm _
          rw [List.get_eq_getElem, h1, List.getElem_append_right (by simp; omega)]
          simp
        rw [hget]
        by_cases hqm : l₀[j.1 - rest₁.length]'hj_l0 < q
        · rw [p8_Mtri_lt_zero q _ hqm, mul_zero, zero_mul]
        · have herase : (hd :: tl).eraseIdx j.1 =
              rest₁.map (fun r => ((1 : Fin 2), r)) ++
              (l₀.eraseIdx (j.1 - rest₁.length)).map (fun m => ((0 : Fin 2), m)) := by
            have h1 : (hd :: tl).eraseIdx j.1 =
                (rest₁.map (fun r => ((1 : Fin 2), r)) ++ l₀.map (fun m => ((0 : Fin 2), m))).eraseIdx j.1 :=
              congrArg (fun xs => xs.eraseIdx j.1) htail.symm
            rw [h1, List.eraseIdx_append_of_length_le (by simp; omega), List.length_map,
              p8_list_map_eraseIdx]
          rw [herase, ih (l₀.eraseIdx (j.1 - rest₁.length)) (by
            have hsum_er := p8_list_sum_eraseIdx (l₀.map fun m => 2 * m + 1)
              ⟨j.1 - rest₁.length, by simpa using hj_l0⟩
            rw [p8_list_map_eraseIdx] at hsum_er
            simp only [List.get_eq_getElem, List.getElem_map] at hsum_er
            simp only [List.map_cons, List.sum_cons] at hgt
            omega), mul_zero]

private lemma p8_pfaff_Mtri_eq :
    ∀ (l₁ l₀ : List ℕ),
      l₁.Pairwise (· < ·) → l₀.Pairwise (· < ·) →
      (l₁.map fun q => 2 * q + 1).sum = (l₀.map fun m => 2 * m + 1).sum →
      (l₁ ≠ l₀ → pfaffianList p8_Mtri (l₁.map (fun q => ((1 : Fin 2), q)) ++ l₀.map (fun m => ((0 : Fin 2), m))) = 0) ∧
      (l₁ = l₀ → pfaffianList p8_Mtri (l₁.map (fun q => ((1 : Fin 2), q)) ++ l₀.map (fun m => ((0 : Fin 2), m))) ≠ 0) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₀ _ _ hsum
    have hl0 : l₀ = [] := by
      cases l₀ with
      | nil => rfl
      | cons m rest => simp at hsum; omega
    subst hl0
    exact ⟨fun h => (h rfl).elim, fun _ => by simp [pfaffianList]⟩
  | cons q rest₁ ih =>
    intro l₀ hp1 hp0 hsum
    have hrest1_p : rest₁.Pairwise (· < ·) := (List.pairwise_cons.mp hp1).2
    have hq_lt_rest : ∀ r ∈ rest₁, q < r := (List.pairwise_cons.mp hp1).1
    have hl0_ne : l₀ ≠ [] := by intro h; subst h; simp at hsum
    cases htail : (rest₁.map (fun r => ((1 : Fin 2), r)) ++ l₀.map (fun m => ((0 : Fin 2), m))) with
    | nil =>
      exfalso; apply hl0_ne
      have hlen := congrArg List.length htail; simp at hlen
      exact hlen.2
    | cons hd tl =>
      have hlen_tail : (hd :: tl).length = rest₁.length + l₀.length := by
        rw [← htail, List.length_append, List.length_map, List.length_map]
      have hterm : ∀ j : Fin (hd :: tl).length,
          (-1 : ℚ) ^ j.1 * p8_Mtri ((1 : Fin 2), q) ((hd :: tl).get j) *
            pfaffianList p8_Mtri ((hd :: tl).eraseIdx j.1) =
          if hj1 : rest₁.length ≤ j.1 then
            if _hj2 : l₀[j.1 - rest₁.length]'(by have := j.2; omega) = q then
              (-1 : ℚ) ^ j.1 * (-1 : ℚ) ^ q *
                pfaffianList p8_Mtri (rest₁.map (fun r => ((1 : Fin 2), r)) ++
                  (l₀.eraseIdx (j.1 - rest₁.length)).map (fun m => ((0 : Fin 2), m)))
            else 0
          else 0 := by
        intro j
        by_cases hlt_len : j.1 < rest₁.length
        · rw [dif_neg (by omega)]
          have hget : (hd :: tl).get j = ((1 : Fin 2), rest₁[j.1]) := by
            have h1 : (hd :: tl)[j.1]'j.2 =
                (rest₁.map (fun r => ((1 : Fin 2), r)) ++ l₀.map (fun m => ((0 : Fin 2), m)))[j.1]'(by rw [htail]; exact j.2) :=
              List.getElem_of_eq htail.symm _
            rw [List.get_eq_getElem, h1, List.getElem_append_left (by simp [hlt_len])]; simp
          rw [hget]; simp [p8_Mtri]
        · have hj_l0 : j.1 - rest₁.length < l₀.length := by have := j.2; omega
          have hget : (hd :: tl).get j = ((0 : Fin 2), l₀[j.1 - rest₁.length]'hj_l0) := by
            have h1 : (hd :: tl)[j.1]'j.2 =
                (rest₁.map (fun r => ((1 : Fin 2), r)) ++ l₀.map (fun m => ((0 : Fin 2), m)))[j.1]'(by rw [htail]; exact j.2) :=
              List.getElem_of_eq htail.symm _
            rw [List.get_eq_getElem, h1, List.getElem_append_right (by simp; omega)]; simp
          have herase : (hd :: tl).eraseIdx j.1 =
              rest₁.map (fun r => ((1 : Fin 2), r)) ++
              (l₀.eraseIdx (j.1 - rest₁.length)).map (fun m => ((0 : Fin 2), m)) := by
            have h1 : (hd :: tl).eraseIdx j.1 =
                (rest₁.map (fun r => ((1 : Fin 2), r)) ++ l₀.map (fun m => ((0 : Fin 2), m))).eraseIdx j.1 :=
              congrArg (fun xs => xs.eraseIdx j.1) htail.symm
            rw [h1, List.eraseIdx_append_of_length_le (by simp; omega), List.length_map,
              p8_list_map_eraseIdx]
          rw [hget, herase, dif_pos (by omega)]
          by_cases hqm : l₀[j.1 - rest₁.length]'hj_l0 = q
          · rw [dif_pos hqm, hqm, p8_Mtri_diag]
          · rw [dif_neg hqm]
            rcases lt_or_gt_of_ne hqm with hlt | hgt
            · rw [p8_Mtri_lt_zero q _ hlt, mul_zero, zero_mul]
            · rw [p8_pfaff_Mtri_gt rest₁ (l₀.eraseIdx (j.1 - rest₁.length)) (by
                have hsum_er := p8_list_sum_eraseIdx (l₀.map fun m => 2 * m + 1)
                  ⟨j.1 - rest₁.length, by simpa using hj_l0⟩
                rw [p8_list_map_eraseIdx] at hsum_er
                simp only [List.get_eq_getElem, List.getElem_map] at hsum_er
                simp only [List.map_cons, List.sum_cons] at hsum
                omega), mul_zero]
      have hpf_eq : pfaffianList p8_Mtri ((q :: rest₁).map (fun r => ((1 : Fin 2), r)) ++
          l₀.map (fun m => ((0 : Fin 2), m))) =
          ∑ j : Fin (hd :: tl).length,
            if hj1 : rest₁.length ≤ j.1 then
              if _hj2 : l₀[j.1 - rest₁.length]'(by have := j.2; omega) = q then
                (-1 : ℚ) ^ j.1 * (-1 : ℚ) ^ q *
                  pfaffianList p8_Mtri (rest₁.map (fun r => ((1 : Fin 2), r)) ++
                    (l₀.eraseIdx (j.1 - rest₁.length)).map (fun m => ((0 : Fin 2), m)))
              else 0
            else 0 := by
        simp only [List.map_cons, List.cons_append]
        rw [htail]
        conv_lhs => unfold pfaffianList
        exact Finset.sum_congr rfl fun j _ => hterm j
      rw [hpf_eq]
      constructor
      · intro hne
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hj1 hj2
        · have hj_l0 : j.1 - rest₁.length < l₀.length := by have := j.2; omega
          have hsub_eq : (rest₁.map fun r => 2 * r + 1).sum =
              ((l₀.eraseIdx (j.1 - rest₁.length)).map fun m => 2 * m + 1).sum := by
            have hsum_er := p8_list_sum_eraseIdx (l₀.map fun m => 2 * m + 1)
              ⟨j.1 - rest₁.length, by simpa using hj_l0⟩
            rw [p8_list_map_eraseIdx] at hsum_er
            simp only [List.get_eq_getElem, List.getElem_map] at hsum_er
            simp only [List.map_cons, List.sum_cons] at hsum
            omega
          have hne_sub : rest₁ ≠ l₀.eraseIdx (j.1 - rest₁.length) := by
            intro heq
            have h0 : j.1 - rest₁.length = 0 := by
              by_contra hpos
              have hlt0 : 0 < j.1 - rest₁.length := by omega
              have hmem0 : l₀[0]'(by omega) ∈ l₀.eraseIdx (j.1 - rest₁.length) := by
                have h1 : (l₀.eraseIdx (j.1 - rest₁.length))[0]'(by
                  rw [List.length_eraseIdx_of_lt hj_l0]; omega) = l₀[0]'(by omega) :=
                  List.getElem_eraseIdx_of_lt _ hlt0
                rw [← h1]; exact List.getElem_mem _
              rw [← heq] at hmem0
              have hq_lt0 : q < l₀[0]'(by omega) := hq_lt_rest _ hmem0
              have h0_lt_j : l₀[0]'(by omega) < l₀[j.1 - rest₁.length]'hj_l0 :=
                List.pairwise_iff_getElem.mp hp0 0 (j.1 - rest₁.length) (by omega) hj_l0 hlt0
              rw [hj2] at h0_lt_j; omega
            cases l₀ with
            | nil => exact hl0_ne rfl
            | cons m rest₀ =>
              simp only [h0, List.getElem_cons_zero] at hj2
              simp only [h0, List.eraseIdx_zero, List.tail_cons] at heq
              exact hne (by rw [hj2, heq])
          rw [(ih (l₀.eraseIdx (j.1 - rest₁.length)) hrest1_p (hp0.sublist (List.eraseIdx_sublist _ _)) hsub_eq).1 hne_sub,
            mul_zero]
        · rfl
        · rfl
      · intro heq
        subst heq
        have hj0_lt : rest₁.length < (hd :: tl).length := by
          have : (q :: rest₁).length = rest₁.length + 1 := rfl; omega
        let j₀ : Fin (hd :: tl).length := ⟨rest₁.length, hj0_lt⟩
        rw [Finset.sum_eq_single j₀]
        · rw [dif_pos (le_refl _), dif_pos (by simp [j₀])]
          have her0 : (q :: rest₁).eraseIdx (j₀.1 - rest₁.length) = rest₁ := by simp [j₀]
          rw [her0]
          have hsub_ih := (ih rest₁ hrest1_p hrest1_p rfl).2 rfl
          refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))) hsub_ih
        · intro j _ hne_j
          by_cases hj1 : rest₁.length ≤ j.1
          · rw [dif_pos hj1, dif_neg]
            intro hget_q
            have hpos : 0 < j.1 - rest₁.length := by
              have : j.1 ≠ rest₁.length := fun h => hne_j (Fin.ext h)
              omega
            have hlt_len : j.1 - rest₁.length < (q :: rest₁).length := by have := j.2; omega
            have hlt_q : (q :: rest₁)[0]'(by simp) < (q :: rest₁)[j.1 - rest₁.length]'hlt_len :=
              List.pairwise_iff_getElem.mp hp1 0 (j.1 - rest₁.length) (by simp) hlt_len hpos
            simp only [List.getElem_cons_zero] at hlt_q
            omega
          · rw [dif_neg hj1]
        · intro h; exact (h (Finset.mem_univ _)).elim

/-- Exact polynomial clearing: for `I = ![∅, x, b]` at `![0, X, 1]`, `(1 - X)^d * Pf` is a polynomial,
hence `P I` is divisible by `X^d` where `d = (g + e_b) / 2`. -/
private lemma p8_pfaff_poly_clear_aux {k : ℕ} (z : Fin k → RatFunc ℚ)
    (l : List (Fin k × ℕ)) (Q : Polynomial ℚ)
    (hdiv : ∀ u ∈ l, ∀ v ∈ l, u.1 ≠ v.1 →
      ∃ p : Polynomial ℚ,
        algebraMap (Polynomial ℚ) (RatFunc ℚ) p =
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (Q ^ (u.2 + v.2 + 1)) * cauchyPairEntry z u v) :
    ∃ R : Polynomial ℚ,
      algebraMap (Polynomial ℚ) (RatFunc ℚ) R =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (Q ^ ((l.map fun u => 2 * u.2 + 1).sum / 2)) *
          pfaffianList (cauchyPairEntry z) l := by
  by_cases hodd : l.length % 2 = 1
  · refine ⟨0, ?_⟩
    rw [local_conc_step1.2.1 _ _ hodd, mul_zero, map_zero]
  · -- Strong induction on `l.length`
    suffices ∀ n : ℕ, ∀ l' : List (Fin k × ℕ), l'.length = n → l'.length % 2 = 0 →
        (∀ u ∈ l', ∀ v ∈ l', u.1 ≠ v.1 →
          ∃ p : Polynomial ℚ,
            algebraMap (Polynomial ℚ) (RatFunc ℚ) p =
              algebraMap (Polynomial ℚ) (RatFunc ℚ) (Q ^ (u.2 + v.2 + 1)) * cauchyPairEntry z u v) →
        ∃ R : Polynomial ℚ,
          algebraMap (Polynomial ℚ) (RatFunc ℚ) R =
            algebraMap (Polynomial ℚ) (RatFunc ℚ) (Q ^ ((l'.map fun u => 2 * u.2 + 1).sum / 2)) *
              pfaffianList (cauchyPairEntry z) l' by
      exact this l.length l rfl (by omega) hdiv
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro l' hlen heven hdiv'
      match l' with
      | [] => exact ⟨1, by simp [pfaffianList]⟩
      | [_] => simp at heven
      | a :: b :: rest =>
        let tail := b :: rest
        have hstep : ∀ j : Fin tail.length,
            ∃ Rj : Polynomial ℚ,
              algebraMap (Polynomial ℚ) (RatFunc ℚ) Rj =
                algebraMap (Polynomial ℚ) (RatFunc ℚ) (Q ^ (((a :: tail).map fun u => 2 * u.2 + 1).sum / 2)) *
                  ((-1 : RatFunc ℚ) ^ j.1 * cauchyPairEntry z a (tail.get j) *
                    pfaffianList (cauchyPairEntry z) (tail.eraseIdx j.1)) := by
          intro j
          by_cases hsame : a.1 = (tail.get j).1
          · refine ⟨0, ?_⟩
            simp [cauchyPairEntry, hsame]
          · obtain ⟨p_e, hp_e⟩ := hdiv' a (by simp) (tail.get j) (List.mem_cons_of_mem a (List.get_mem tail j)) hsame
            have her_len : (tail.eraseIdx j.1).length < n := by
              rw [List.length_eraseIdx_of_lt j.2]; simp only [List.length_cons, tail] at hlen ⊢; omega
            have her_ev : (tail.eraseIdx j.1).length % 2 = 0 := by
              rw [List.length_eraseIdx_of_lt j.2]; simp only [List.length_cons, tail] at heven ⊢; omega
            have hdiv_sub : ∀ u ∈ tail.eraseIdx j.1, ∀ v ∈ tail.eraseIdx j.1, u.1 ≠ v.1 →
                ∃ p : Polynomial ℚ,
                  algebraMap (Polynomial ℚ) (RatFunc ℚ) p =
                    algebraMap (Polynomial ℚ) (RatFunc ℚ) (Q ^ (u.2 + v.2 + 1)) * cauchyPairEntry z u v :=
              fun u hu v hv hne =>
                hdiv' u (List.mem_cons_of_mem a (List.mem_of_mem_eraseIdx hu))
                  v (List.mem_cons_of_mem a (List.mem_of_mem_eraseIdx hv)) hne
            obtain ⟨R_sub, hR_sub⟩ := ih _ her_len (tail.eraseIdx j.1) rfl her_ev hdiv_sub
            have hsum_er := p8_list_sum_eraseIdx (tail.map fun u => 2 * u.2 + 1)
              ⟨j.1, by simp [j.2]⟩
            rw [p8_list_map_eraseIdx] at hsum_er
            simp only [List.get_eq_getElem, List.getElem_map] at hsum_er
            have hev_sub : ((tail.eraseIdx j.1).map fun u => 2 * u.2 + 1).sum % 2 = 0 := by
              have hmod : ∀ xs : List (Fin k × ℕ),
                  (xs.map fun u => 2 * u.2 + 1).sum % 2 = xs.length % 2 := by
                intro xs; induction xs with
                | nil => simp
                | cons x xs' ihx => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
              rw [hmod, her_ev]
            have hexp_eq : ((a :: tail).map fun u => 2 * u.2 + 1).sum / 2 =
                (a.2 + (tail.get j).2 + 1) + ((tail.eraseIdx j.1).map fun u => 2 * u.2 + 1).sum / 2 := by
              simp only [List.map_cons, List.sum_cons, List.get_eq_getElem] at hsum_er ⊢
              omega
            refine ⟨(-1 : Polynomial ℚ) ^ j.1 * p_e * R_sub, ?_⟩
            rw [hexp_eq, pow_add, map_mul, map_mul, map_mul, map_pow, map_neg, map_one, hp_e, hR_sub]
            ring
        choose Rj hRj using hstep
        refine ⟨∑ j : Fin tail.length, Rj j, ?_⟩
        rw [map_sum]
        unfold pfaffianList
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => hRj j

private def p8_pairI {e₀ e₁ : ℕ} (E₀ : StrictPart e₀) (E₁ : StrictPart e₁) :
    ∀ i : Fin 2, StrictPart (![e₀, e₁] i)
  | ⟨0, _⟩ => E₀
  | ⟨1, _⟩ => E₁

private def p8_tripleI {e₀ e₁ e₂ : ℕ} (E₀ : StrictPart e₀) (E₁ : StrictPart e₁) (E₂ : StrictPart e₂) :
    ∀ i : Fin 3, StrictPart (![e₀, e₁, e₂] i)
  | ⟨0, _⟩ => E₀
  | ⟨1, _⟩ => E₁
  | ⟨2, _⟩ => E₂

/-- Orthogonality of `twoPt e' g 0 ∅ x` against `pfaffianList (cauchyPairEntry ![0, 1])` for `e' < g` and `e_b ≤ e'`. -/
private lemma p8_twoPt_zero_orth (e' g e_b : ℕ) (x : StrictPart g) (b' : StrictPart e_b)
    (hlt : e' < g) (hpar : (e' + g) % 2 = 0) (_heb : e_b ≤ e') :
    let twoPt := Classical.choose cauchy_cluster_fusion
    (∑ E_0 : StrictPart e',
      pfaffianList (cauchyPairEntry (![0, 1] : Fin 2 → ℚ))
        (cauchyVerts (m := ![e', e_b]) (p8_pairI E_0 b')) *
      (twoPt e' g 0 ⟨∅, by simp⟩ x E_0 : ℚ)) = 0 := by
  intro twoPt
  by_cases hpar_b : (e' + e_b) % 2 = 1
  · refine Finset.sum_eq_zero fun E_0 _ => ?_
    have hodd : (cauchyVerts (m := ![e', e_b]) (p8_pairI E_0 b')).length % 2 = 1 := by
      have hlen_card : ∀ (m : ℕ) (I : StrictPart m), I.1.card % 2 = m % 2 := by
        intro m I
        have h := I.2
        have hmod : (∑ i ∈ I.1, (2 * i + 1)) % 2 = I.1.card % 2 := by
          clear h
          induction I.1 using Finset.induction with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]; omega
        omega
      have hfr : List.finRange 2 = [0, 1] := rfl
      simp only [cauchyVerts, hfr, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.length_append, List.length_map, Finset.length_sort]
      have h1 := hlen_card e' E_0; have h2 := hlen_card e_b b'
      change (E_0.1.card + b'.1.card) % 2 = 1
      omega
    rw [local_conc_step1.2.1 _ _ hodd, zero_mul]
  · let blk : Fin 3 → Fin 2 := ![0, 0, 1]
    let α : Fin 3 → ℚ := ![0, 1, 0]
    let h_sp : Fin 3 → ℕ := ![0, g, e_b]
    have hα : ∀ i i' : Fin 3, blk i = blk i' → i ≠ i' → α i ≠ α i' := by
      intro i i' hb hne; fin_cases i <;> fin_cases i' <;> simp [blk, α] at hb hne ⊢
    obtain ⟨ε_perm, I_fusion, hε, _, hSing, hPair, hExp⟩ :=
      (Classical.choose_spec cauchy_cluster_fusion).1 ℚ blk α hα h_sp
    let p_pts : Fin 2 → ℚ := ![0, 1]
    have hp_inj : Function.Injective p_pts := by
      intro i j h; fin_cases i <;> fin_cases j <;> simp [p_pts] at h ⊢
    obtain ⟨hQ0, _, P_fun, hP_spec⟩ := hExp p_pts hp_inj
    let I_in : ∀ i : Fin 3, StrictPart (h_sp i) := p8_tripleI ⟨∅, by simp⟩ x b'
    obtain ⟨hRat, _, hPS⟩ := hP_spec I_in
    let d : ℕ := (∑ i : Fin 3, h_sp i) / 2
    have hd_eq : d = (g + e_b) / 2 := by
      dsimp only [d, h_sp]; simp [Fin.sum_univ_three]
    let Q_poly : Polynomial ℚ :=
      ∏ y ∈ Finset.univ.filter (fun y : Fin 3 × Fin 3 => y.1 < y.2 ∧ blk y.1 ≠ blk y.2),
        (Polynomial.C (p_pts (blk y.1) - p_pts (blk y.2)) +
          Polynomial.C (α y.1 - α y.2) * Polynomial.X) ^ d
    -- Show `P_fun I_in` is divisible by `X ^ d` in `Polynomial ℚ`!
    let Q_lin : Polynomial ℚ := Polynomial.X - 1
    have hdiv_Q : ∀ u ∈ cauchyVerts I_in, ∀ v ∈ cauchyVerts I_in, u.1 ≠ v.1 →
        ∃ p : Polynomial ℚ,
          algebraMap (Polynomial ℚ) (RatFunc ℚ) p =
            algebraMap (Polynomial ℚ) (RatFunc ℚ) (Q_lin ^ (u.2 + v.2 + 1)) *
              cauchyPairEntry (fun i : Fin 3 => RatFunc.C (p_pts (blk i)) + RatFunc.X * RatFunc.C (α i)) u v := by
      intro u hu v hv hne
      have hu_ne0 : u.1 ≠ 0 := by
        intro h0
        simp only [cauchyVerts, List.mem_flatMap, List.mem_map] at hu
        obtain ⟨s, _, m, hm, rfl⟩ := hu
        dsimp only at h0; subst h0
        simp [I_in, p8_tripleI] at hm
      have hv_ne0 : v.1 ≠ 0 := by
        intro h0
        simp only [cauchyVerts, List.mem_flatMap, List.mem_map] at hv
        obtain ⟨s, _, m, hm, rfl⟩ := hv
        dsimp only at h0; subst h0
        simp [I_in, p8_tripleI] at hm
      have hcases : (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1) := by
        rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
        dsimp only at hu_ne0 hv_ne0 hne ⊢
        fin_cases u1 <;> fin_cases v1 <;> simp at hu_ne0 hv_ne0 hne ⊢
      have hQ_ne : algebraMap (Polynomial ℚ) (RatFunc ℚ) Q_lin ≠ 0 := by
        intro h0
        have : Q_lin = 0 := (FaithfulSMul.algebraMap_injective (Polynomial ℚ) (RatFunc ℚ)) (by simpa using h0)
        have hv1 := congrArg (Polynomial.eval 0) this; simp [Q_lin] at hv1
      have hQ_eq : algebraMap (Polynomial ℚ) (RatFunc ℚ) Q_lin = RatFunc.X - 1 := by
        simp [Q_lin, RatFunc.algebraMap_X]
      rcases hcases with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
      · refine ⟨Polynomial.C ((-1 : ℚ) ^ u.2 * (Nat.choose (u.2 + v.2) u.2 : ℚ)), ?_⟩
        rw [cauchyPairEntry, if_neg hne]
        simp only [cauchyKernel, hu1, hv1, blk, p_pts, α,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, map_zero, map_one, zero_add, mul_one, mul_zero, add_zero]
        have hne_z : (RatFunc.X : RatFunc ℚ) ≠ 1 := by
          intro h; apply hQ_ne; rw [hQ_eq, h, sub_self]
        rw [if_neg hne_z, map_pow, hQ_eq, RatFunc.algebraMap_C]
        have hne_sub : (RatFunc.X - 1 : RatFunc ℚ) ≠ 0 := sub_ne_zero.mpr hne_z
        have h1 : (RatFunc.X - 1 : RatFunc ℚ) ^ (u.2 + v.2 + 1) * (RatFunc.X - 1)⁻¹ ^ (u.2 + v.2 + 1) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hne_sub, one_pow]
        have hC : RatFunc.C ((-1 : ℚ) ^ u.2 * (Nat.choose (u.2 + v.2) u.2 : ℚ)) =
            (-1 : RatFunc ℚ) ^ u.2 * (Nat.choose (u.2 + v.2) u.2 : RatFunc ℚ) := by simp
        rw [hC]
        calc (-1 : RatFunc ℚ) ^ u.2 * (Nat.choose (u.2 + v.2) u.2 : RatFunc ℚ)
            = (-1 : RatFunc ℚ) ^ u.2 * (Nat.choose (u.2 + v.2) u.2 : RatFunc ℚ) *
                ((RatFunc.X - 1 : RatFunc ℚ) ^ (u.2 + v.2 + 1) * (RatFunc.X - 1)⁻¹ ^ (u.2 + v.2 + 1)) := by
              rw [h1, mul_one]
          _ = _ := by ring
      · refine ⟨Polynomial.C ((-1 : ℚ) ^ u.2 * (Nat.choose (u.2 + v.2) u.2 : ℚ) * (-1 : ℚ) ^ (u.2 + v.2 + 1)), ?_⟩
        rw [cauchyPairEntry, if_neg hne]
        simp only [cauchyKernel, hu1, hv1, blk, p_pts, α,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, map_zero, map_one, zero_add, mul_one, mul_zero, add_zero]
        have hne_z : (1 : RatFunc ℚ) ≠ RatFunc.X := by
          intro h; apply hQ_ne; rw [hQ_eq, ← h, sub_self]
        rw [if_neg hne_z, map_pow, hQ_eq, RatFunc.algebraMap_C]
        have hne_sub : (RatFunc.X - 1 : RatFunc ℚ) ≠ 0 := sub_ne_zero.mpr hne_z.symm
        have hinv : (1 - RatFunc.X : RatFunc ℚ)⁻¹ = (-1 : RatFunc ℚ) * (RatFunc.X - 1)⁻¹ := by
          have hneg : (1 - RatFunc.X : RatFunc ℚ) = -(RatFunc.X - 1) := by ring
          rw [hneg, inv_neg]; ring
        rw [hinv, mul_pow]
        have h1 : (RatFunc.X - 1 : RatFunc ℚ) ^ (u.2 + v.2 + 1) *
            ((-1 : RatFunc ℚ) ^ (u.2 + v.2 + 1) * (RatFunc.X - 1)⁻¹ ^ (u.2 + v.2 + 1)) =
            (-1 : RatFunc ℚ) ^ (u.2 + v.2 + 1) := by
          rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ hne_sub, one_pow, mul_one]
        have hC : RatFunc.C ((-1 : ℚ) ^ u.2 * (Nat.choose (u.2 + v.2) u.2 : ℚ) * (-1 : ℚ) ^ (u.2 + v.2 + 1)) =
            (-1 : RatFunc ℚ) ^ u.2 * (Nat.choose (u.2 + v.2) u.2 : RatFunc ℚ) * (-1 : RatFunc ℚ) ^ (u.2 + v.2 + 1) := by
          simp
        rw [hC]
        calc (-1 : RatFunc ℚ) ^ u.2 * (Nat.choose (u.2 + v.2) u.2 : RatFunc ℚ) * (-1 : RatFunc ℚ) ^ (u.2 + v.2 + 1)
            = (-1 : RatFunc ℚ) ^ u.2 * (Nat.choose (u.2 + v.2) u.2 : RatFunc ℚ) *
                ((RatFunc.X - 1 : RatFunc ℚ) ^ (u.2 + v.2 + 1) *
                  ((-1 : RatFunc ℚ) ^ (u.2 + v.2 + 1) * (RatFunc.X - 1)⁻¹ ^ (u.2 + v.2 + 1))) := by rw [h1]
          _ = _ := by ring
    obtain ⟨R_poly, hR_poly⟩ := p8_pfaff_poly_clear_aux
      (fun i : Fin 3 => RatFunc.C (p_pts (blk i)) + RatFunc.X * RatFunc.C (α i)) (cauchyVerts I_in) Q_lin hdiv_Q
    have hverts_sum : ((cauchyVerts I_in).map fun u => 2 * u.2 + 1).sum / 2 = d := by
      have hsum_v : ((cauchyVerts I_in).map fun u => 2 * u.2 + 1).sum = ∑ i : Fin 3, h_sp i := by
        have hfr : List.finRange 3 = [0, 1, 2] := rfl
        simp only [cauchyVerts, hfr, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.map_append, List.sum_append, Fin.sum_univ_three]
        have h1 : ∀ s : Fin 3, (List.map (fun u : Fin 3 × ℕ => 2 * u.2 + 1)
            (List.map (fun g => (s, g)) ((I_in s).1.sort (· ≤ ·)))).sum = h_sp s := by
          intro s
          rw [List.map_map]
          have h2 : (List.map ((fun u : Fin 3 × ℕ => 2 * u.2 + 1) ∘ fun g => (s, g))
              ((I_in s).1.sort (· ≤ ·))).sum =
              ∑ i ∈ ((I_in s).1.sort (· ≤ ·)).toFinset, (2 * i + 1) :=
            (List.sum_toFinset _ (Finset.sort_nodup (I_in s).1 (· ≤ ·))).symm
          rw [h2, Finset.sort_toFinset]; exact (I_in s).2
        rw [h1 0, h1 1, h1 2]; ring
      rw [hsum_v]
    rw [hverts_sum] at hR_poly
    -- `Q_poly` contains `Q_lin ^ d` (from pair `(1, 2)`): `Q_poly = (-1)^d * Q_lin ^ d`!
    have hQ_factor : Q_poly = Polynomial.C ((-1 : ℚ) ^ d) * Q_lin ^ d := by
      have hfilt : (Finset.univ.filter (fun y : Fin 3 × Fin 3 => y.1 < y.2 ∧ blk y.1 ≠ blk y.2)) =
          {((0 : Fin 3), (2 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))} := by
        ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [blk]
      dsimp only [Q_poly]
      rw [hfilt, Finset.prod_pair (by decide)]
      have h02 : Polynomial.C (p_pts (blk 0) - p_pts (blk 2)) +
          Polynomial.C (α 0 - α 2) * Polynomial.X = Polynomial.C (-1 : ℚ) := by
        simp [blk, p_pts, α]
      have h12 : Polynomial.C (p_pts (blk 1) - p_pts (blk 2)) +
          Polynomial.C (α 1 - α 2) * Polynomial.X = Q_lin := by
        simp [blk, p_pts, α, Q_lin]; ring
      rw [h02, h12, map_pow]
    have hP_div : P_fun I_in = Polynomial.C ((-1 : ℚ) ^ d) * R_poly * Polynomial.X ^ d := by
      apply FaithfulSMul.algebraMap_injective (Polynomial ℚ) (RatFunc ℚ)
      rw [hRat]
      let pf : RatFunc ℚ := pfaffianList
        (cauchyPairEntry fun i => RatFunc.C (p_pts (blk i)) + RatFunc.X * RatFunc.C (α i))
        (cauchyVerts I_in)
      change algebraMap (Polynomial ℚ) (RatFunc ℚ) Q_poly * RatFunc.X ^ d * pf = _
      rw [hQ_factor]
      simp only [map_mul, map_pow, RatFunc.algebraMap_X]
      have hQ_pow : algebraMap (Polynomial ℚ) (RatFunc ℚ) Q_lin ^ d =
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (Q_lin ^ d) := (map_pow _ _ _).symm
      calc algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C (-1)) ^ d *
              algebraMap (Polynomial ℚ) (RatFunc ℚ) Q_lin ^ d * RatFunc.X ^ d * pf
          = algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C (-1)) ^ d *
              (algebraMap (Polynomial ℚ) (RatFunc ℚ) (Q_lin ^ d) * pf) * RatFunc.X ^ d := by
            rw [hQ_pow]; ring
        _ = algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C (-1)) ^ d *
              algebraMap (Polynomial ℚ) (RatFunc ℚ) R_poly * RatFunc.X ^ d := by rw [← hR_poly]
    -- Therefore in `PowerSeries ℚ`, `coeff n (P_fun I_in) = 0` for all `n < d`, hence `coeff n S_I = 0` for all `n < d`!
    let S_fun : ℕ → ℚ := fun n =>
      (ε_perm : ℚ) *
        ∑ e : Fin 2 → Fin (2 * n + 1),
          if ∑ j : Fin 2, (e j).1 = 2 * n then
            ∑ E : ∀ j : Fin 2, StrictPart (e j).1,
              pfaffianList (cauchyPairEntry p_pts) (cauchyVerts E) *
                ∏ j : Fin 2, I_fusion j (e j).1 (fun i => I_in i.1) (E j)
          else 0
    have hS_zero : ∀ n < d, S_fun n = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn
        have hP_coeff : PowerSeries.coeff n (P_fun I_in : PowerSeries ℚ) = 0 := by
          rw [Polynomial.coeff_coe, hP_div, Polynomial.coeff_mul_X_pow']
          rw [if_neg (by omega)]
        have hprod_coeff := congrArg (PowerSeries.coeff n) hPS
        rw [hP_coeff, PowerSeries.coeff_mul] at hprod_coeff
        have hsum_single : (∑ x ∈ Finset.antidiagonal n,
            PowerSeries.coeff x.1 (Q_poly : PowerSeries ℚ) *
              PowerSeries.coeff x.2 (PowerSeries.mk S_fun)) =
            Q_poly.eval 0 * S_fun n := by
          rw [Finset.sum_eq_single (0, n)]
          · simp [Polynomial.coeff_zero_eq_eval_zero]
          · intro x hx hne
            have hx_add := Finset.mem_antidiagonal.mp hx
            have hx2_lt : x.2 < n := by
              by_contra hge
              have : x.1 = 0 ∧ x.2 = n := by omega
              exact hne (Prod.ext this.1 this.2)
            rw [PowerSeries.coeff_mk, ih x.2 hx2_lt (lt_trans hx2_lt hn), mul_zero]
          · intro h; exact (h (Finset.mem_antidiagonal.mpr (zero_add n))).elim
        rw [hsum_single] at hprod_coeff
        have hQ_ne0 : Q_poly.eval 0 ≠ 0 := hQ0
        exact (mul_eq_zero.mp hprod_coeff.symm).resolve_left hQ_ne0
    -- Apply `hS_zero` at `n = (e' + e_b) / 2 < d`!
    have hn_lt : (e' + e_b) / 2 < d := by rw [hd_eq]; omega
    have hSn := hS_zero ((e' + e_b) / 2) hn_lt
    have h2n : 2 * ((e' + e_b) / 2) = e' + e_b := by omega
    have hε_ne : (ε_perm : ℚ) ≠ 0 := by rcases hε with h1 | h1 <;> simp [h1]
    dsimp only [S_fun] at hSn
    have hsum0 := (mul_eq_zero.mp hSn).resolve_left hε_ne
    -- Simplify `hsum0` using `hSing` (singleton at `j = 1`) and `hPair` (two-point at `j = 0`)!
    let e_tgt : Fin 2 → Fin (2 * ((e' + e_b) / 2) + 1) :=
      ![⟨e', by omega⟩, ⟨e_b, by omega⟩]
    have h_only_etgt : ∀ e : Fin 2 → Fin (2 * ((e' + e_b) / 2) + 1),
        e ≠ e_tgt →
        (if ∑ j : Fin 2, (e j).1 = 2 * ((e' + e_b) / 2) then
          ∑ E : ∀ j : Fin 2, StrictPart (e j).1,
            pfaffianList (cauchyPairEntry p_pts) (cauchyVerts E) *
              ∏ j : Fin 2, I_fusion j (e j).1 (fun i => I_in i.1) (E j)
        else 0) = 0 := by
      intro e hne
      split_ifs with hse
      · refine Finset.sum_eq_zero fun E _ => ?_
        have hSing1 := hSing 1 2 (by intro i; fin_cases i <;> simp [blk]) (by simp [α]) (e 1).1
          (fun i => I_in i.1) (E 1)
        have hne_E1 : (E 1).1 ≠ b'.1 := by
          intro heq
          have h1 : (e 1).1 = e_b := by
            have := (E 1).2; rw [heq, b'.2] at this; exact this.symm
          have h0 : (e 0).1 = e' := by simp [Fin.sum_univ_two] at hse; omega
          apply hne; funext j; fin_cases j
          · exact Fin.ext (by simp [e_tgt, h0])
          · exact Fin.ext (by simp [e_tgt, h1])
        have hIf1 : I_fusion 1 (e 1).1 (fun i => I_in i.1) (E 1) = 0 := by
          rw [hSing1, if_neg]; simpa [I_in, p8_tripleI] using hne_E1
        simp [Fin.prod_univ_two, hIf1]
      · rfl
    rw [Finset.sum_eq_single e_tgt (fun e _ hne => h_only_etgt e hne) (fun h => (h (Finset.mem_univ _)).elim),
      if_pos (by rw [Fin.sum_univ_two]; change e' + e_b = _; omega)] at hsum0
    -- Split `E : ∀ j : Fin 2, StrictPart (e_tgt j).1` via `ePi` and collapse `E 1 = b'`!
    let ePi : (StrictPart e' × StrictPart e_b) ≃ (∀ j : Fin 2, StrictPart (e_tgt j).1) :=
      { toFun := fun p j =>
          if h0 : j = 0 then h0.symm ▸ p.1
          else (show j = 1 by fin_cases j <;> simp at h0 ⊢).symm ▸ p.2
        invFun := fun E => (E 0, E 1)
        left_inv := fun ⟨_, _⟩ => by simp
        right_inv := fun E => by
          funext j
          by_cases h0 : j = 0
          · subst h0; simp
          · have h1 : j = 1 := by fin_cases j <;> simp at h0 ⊢
            subst h1; simp }
    suffices h_eq : (∑ E_0 : StrictPart e',
        pfaffianList (cauchyPairEntry (![0, 1] : Fin 2 → ℚ))
          (cauchyVerts (m := ![e', e_b]) (p8_pairI E_0 b')) *
        (twoPt e' g 0 ⟨∅, by simp⟩ x E_0 : ℚ)) =
        ∑ E : ∀ j : Fin 2, StrictPart (e_tgt j).1,
          pfaffianList (cauchyPairEntry p_pts) (cauchyVerts E) *
            ∏ j : Fin 2, I_fusion j (e_tgt j).1 (fun i => I_in i.1) (E j) by
      rw [h_eq, hsum0]
    rw [← Equiv.sum_comp ePi, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun E_0 _ => ?_
    rw [Finset.sum_eq_single b']
    · have he0 : ePi (E_0, b') 0 = E_0 := by simp [ePi]; rfl
      have he1 : ePi (E_0, b') 1 = b' := by simp [ePi]; rfl
      rw [Fin.prod_univ_two, he0, he1]
      have hSing1 := hSing 1 2 (by intro i; fin_cases i <;> simp [blk]) (by simp [α]) (e_tgt 1).1
        (fun i => I_in i.1) b'
      have hIf1 : I_fusion 1 (e_tgt 1).1 (fun i => I_in i.1) b' = 1 := by
        rw [hSing1, if_pos]; simp [I_in, p8_tripleI]
      have hPair0 := hPair 0 0 1 (by decide) (by intro i; fin_cases i <;> simp [blk])
        (by simp [α]) (by simp [α]) (e_tgt 0).1 (fun i => I_in i.1) E_0
      have hIf0 : I_fusion 0 (e_tgt 0).1 (fun i => I_in i.1) E_0 =
          (twoPt e' g 0 ⟨∅, by simp⟩ x E_0 : ℚ) := by
        rw [hPair0]; rfl
      rw [hIf0, hIf1, mul_one]
      have hcv_eq : cauchyVerts (m := fun j => (e_tgt j).1) (ePi (E_0, b')) =
          cauchyVerts (m := ![e', e_b]) (p8_pairI E_0 b') := by
        have hfr : List.finRange 2 = [0, 1] := rfl
        simp only [cauchyVerts, hfr, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          he0, he1, p8_pairI]
      rw [hcv_eq]
    · intro E_1 _ hne1
      have he1 : ePi (E_0, E_1) 1 = E_1 := by simp [ePi]; rfl
      rw [Fin.prod_univ_two, he1]
      have hSing1 := hSing 1 2 (by intro i; fin_cases i <;> simp [blk]) (by simp [α]) (e_tgt 1).1
        (fun i => I_in i.1) E_1
      have hIf1 : I_fusion 1 (e_tgt 1).1 (fun i => I_in i.1) E_1 = 0 := by
        rw [hSing1, if_neg]; intro heq; apply hne1; exact Subtype.ext (by simpa [I_in, p8_tripleI] using heq)
      rw [hIf1, mul_zero, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim

private lemma p8_finset_sort_pairwise_lt (s : Finset ℕ) :
    (s.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (s.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort s (· ≤ ·)
  have hnd : (s.sort (· ≤ ·)).Nodup := Finset.sort_nodup s (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle ⊢
  intro i j hi hj hij
  have h1 := hle i j hi hj hij
  have hne_fin : (⟨i, hi⟩ : Fin (s.sort (· ≤ ·)).length) ≠ ⟨j, hj⟩ :=
    fun h => by have := congrArg Fin.val h; dsimp at this; omega
  have hne : (s.sort (· ≤ ·))[i]'hi ≠ (s.sort (· ≤ ·))[j]'hj :=
    (List.nodup_iff_injective_getElem.mp hnd).ne hne_fin
  exact lt_of_le_of_ne h1 hne

private lemma p8_fin_card_mod2 {m : ℕ} (I : StrictPart m) : I.1.card % 2 = m % 2 := by
  have h := I.2
  have hmod : (∑ i ∈ I.1, (2 * i + 1)) % 2 = I.1.card % 2 := by
    clear h
    induction I.1 using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]; omega
  omega

private lemma p8_list_perm_ofFn_sort (k : ℕ) (f : Fin k → ℕ) (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin k),
      List.ofFn (f ∘ σ) = ((Finset.univ.image f).sort (· ≤ ·)) := by
  let S : Finset ℕ := Finset.univ.image f
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  let l := S.sort (· ≤ ·)
  have hlen : l.length = k := by rw [Finset.length_sort, hcard]
  have hget_mem : ∀ j : Fin k, l[j.1]'(by omega) ∈ S := fun j =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  choose g hg using fun j : Fin k => Finset.mem_image.mp (hget_mem j)
  have hg_inj : Function.Injective g := by
    intro j₁ j₂ heq
    have h1 : l[j₁.1]'(by omega) = l[j₂.1]'(by omega) := by
      rw [← (hg j₁).2, ← (hg j₂).2, heq]
    have hnd : l.Nodup := Finset.sort_nodup S (· ≤ ·)
    have hfin := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨j₁.1, by omega⟩) (a₂ := ⟨j₂.1, by omega⟩) h1
    exact Fin.ext (congrArg (Fin.val (n := l.length)) hfin)
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  refine ⟨σ, List.ext_getElem (by rw [List.length_ofFn]; exact hlen.symm) fun i hi1 hi2 => ?_⟩
  simp only [List.getElem_ofFn, Function.comp_apply]
  have hik : i < k := by rw [List.length_ofFn] at hi1; exact hi1
  exact (hg ⟨i, hik⟩).2

/-- **Part (8a.1):** `e' < g → twoPt e' g 0 ∅ x b = 0`. -/
private lemma part8a_twoPt_zero_lt (e' g : ℕ) (x : StrictPart g) (b : StrictPart e')
    (hlt : e' < g) :
    (Classical.choose cauchy_cluster_fusion) e' g 0 ⟨∅, by simp⟩ x b = 0 := by
  let twoPt := Classical.choose cauchy_cluster_fusion
  by_cases hpar : (e' + g) % 2 = 1
  · exact local_conc_step3.2.1 e' g 0 ⟨∅, by simp⟩ x b (by omega)
  · have hpar0 : (e' + g) % 2 = 0 := by omega
    suffices hQ : (twoPt e' g 0 ⟨∅, by simp⟩ x b : ℚ) = 0 by exact_mod_cast hQ
    let bList : List ℕ := b.1.sort (· ≤ ·)
    have hb_pw : bList.Pairwise (· < ·) := p8_finset_sort_pairwise_lt b.1
    have hb_sum : (bList.map fun q => 2 * q + 1).sum = e' := by
      have h1 : (bList.map fun q => 2 * q + 1).sum = ∑ q ∈ bList.toFinset, (2 * q + 1) :=
        (List.sum_toFinset _ (Finset.sort_nodup b.1 (· ≤ ·))).symm
      rw [h1, Finset.sort_toFinset]; exact b.2
    let M_orig : (Fin 2 × ℕ) → (Fin 2 × ℕ) → ℚ := cauchyPairEntry (![0, 1] : Fin 2 → ℚ)
    have hM_skew : ∀ u v, M_orig v u = - M_orig u v := by
      intro ⟨u1, u2⟩ ⟨v1, v2⟩
      unfold M_orig cauchyPairEntry cauchyKernel
      fin_cases u1 <;> fin_cases v1 <;> simp
      · have hch : Nat.choose (v2 + u2) v2 = Nat.choose (u2 + v2) u2 := by
          rw [add_comm v2 u2, Nat.choose_symm_add]
        have hp : (-1 : ℚ) ^ (u2 + v2 + 1) = -((-1 : ℚ) ^ u2 * (-1 : ℚ) ^ v2) := by
          rw [pow_add, pow_add, pow_one]; ring
        have hsq : (-1 : ℚ) ^ u2 * (-1 : ℚ) ^ u2 = 1 := by rw [← mul_pow]; norm_num
        rw [hch, hp]
        calc (-1 : ℚ) ^ v2 * (Nat.choose (u2 + v2) u2 : ℚ)
            = (-1 : ℚ) ^ v2 * (Nat.choose (u2 + v2) u2 : ℚ) * ((-1 : ℚ) ^ u2 * (-1 : ℚ) ^ u2) := by rw [hsq, mul_one]
          _ = -((-1 : ℚ) ^ u2 * (Nat.choose (u2 + v2) u2 : ℚ) * -((-1 : ℚ) ^ u2 * (-1 : ℚ) ^ v2)) := by ring
      · have hch : Nat.choose (v2 + u2) v2 = Nat.choose (u2 + v2) u2 := by
          rw [add_comm v2 u2, Nat.choose_symm_add]
        have hp : (-1 : ℚ) ^ (v2 + u2 + 1) = -((-1 : ℚ) ^ v2 * (-1 : ℚ) ^ u2) := by
          rw [pow_add, pow_add, pow_one]; ring
        have hsq : (-1 : ℚ) ^ v2 * (-1 : ℚ) ^ v2 = 1 := by rw [← mul_pow]; norm_num
        rw [hch, hp]
        calc (-1 : ℚ) ^ v2 * (Nat.choose (u2 + v2) u2 : ℚ) * -((-1 : ℚ) ^ v2 * (-1 : ℚ) ^ u2)
            = -((-1 : ℚ) ^ u2 * (Nat.choose (u2 + v2) u2 : ℚ)) * ((-1 : ℚ) ^ v2 * (-1 : ℚ) ^ v2) := by ring
          _ = -((-1 : ℚ) ^ u2 * (Nat.choose (u2 + v2) u2 : ℚ)) := by rw [hsq, mul_one]
    have hM_diag : ∀ u, M_orig u u = 0 := fun u => by simp [M_orig, cauchyPairEntry]
    -- Show that for EVERY `E_0 : StrictPart e'`, `pfaffianList p8_Mtri (bList ++ L_0)` expands as a linear
    -- combination of `pfaffianList M_orig (cauchyVerts ![E_0, b'])` with coefficients independent of `E_0`!
    let CoeffDom := { f : Fin bList.length → Fin (e' + 1) //
      Function.Injective f ∧ ∀ i : Fin bList.length, (f i).1 ≤ bList[i.1]'i.2 }
    have hf_le_sum : ∀ f : CoeffDom,
        (∑ n ∈ Finset.univ.image (fun i : Fin bList.length => (f.1 i).1), (2 * n + 1)) ≤ e' := by
      intro f
      have hinj : Function.Injective (fun i : Fin bList.length => (f.1 i).1) :=
        fun i j h => f.2.1 (Fin.ext h)
      rw [Finset.sum_image (fun i _ j _ h => hinj h)]
      calc ∑ i : Fin bList.length, (2 * (f.1 i).1 + 1)
          ≤ ∑ i : Fin bList.length, (2 * bList[i.1]'i.2 + 1) :=
            Finset.sum_le_sum fun i _ => by have := f.2.2 i; omega
        _ = (bList.map fun q => 2 * q + 1).sum := by
            rw [← List.sum_ofFn]
            congr 1; exact List.ext_getElem (by simp) fun i hi1 hi2 => by simp
        _ = e' := hb_sum
    let bPartOf (f : CoeffDom) :
        StrictPart (∑ n ∈ Finset.univ.image (fun i : Fin bList.length => (f.1 i).1), (2 * n + 1)) :=
      ⟨Finset.univ.image (fun i : Fin bList.length => (f.1 i).1), rfl⟩
    let wOf (f : CoeffDom) : ℚ :=
      let σ := Classical.choose (p8_list_perm_ofFn_sort bList.length (fun i => (f.1 i).1)
        (fun i j h => f.2.1 (Fin.ext h)))
      (∏ i : Fin bList.length, (Nat.choose (bList[i.1]'i.2) (f.1 i).1 : ℚ)) *
        (Equiv.Perm.sign σ : ℚ) * (-1 : ℚ) ^ (bList.length * e')
    have hkey : ∀ E_0 : StrictPart e',
        pfaffianList p8_Mtri (bList.map (fun q => ((1 : Fin 2), q)) ++
          (E_0.1.sort (· ≤ ·)).map (fun m => ((0 : Fin 2), m))) =
        ∑ f : CoeffDom,
          wOf f * pfaffianList M_orig
            (cauchyVerts (m := ![e', (bPartOf f).1.sum fun n => 2 * n + 1])
              (p8_pairI E_0 (bPartOf f))) := by
      intro E_0
      let L_0 : List ℕ := E_0.1.sort (· ≤ ·)
      let N : ℕ := bList.length + L_0.length
      let β := Fin 2 × Fin (e' + 1)
      let M_β : β → β → ℚ := fun u v => M_orig (u.1, u.2.1) (v.1, v.2.1)
      let c_mat : Fin N → β → ℚ := fun i u =>
        if hi : i.1 < bList.length then
          if u.1 = 1 ∧ u.2.1 ≤ bList[i.1]'hi then (Nat.choose (bList[i.1]'hi) u.2.1 : ℚ) else 0
        else
          if u.1 = 0 ∧ u.2.1 = L_0[i.1 - bList.length]'(by omega) then 1 else 0
      -- Verify the bilinear matrix entry equals `p8_Mtri` on `bList.map (1, ·) ++ L_0.map (0, ·)`!
      let vList : List (Fin 2 × ℕ) :=
        bList.map (fun q => ((1 : Fin 2), q)) ++ L_0.map (fun m => ((0 : Fin 2), m))
      have hv_len : vList.length = N := by simp [vList, N]
      have hbilin : ∀ i j : Fin N,
          (∑ a : β, ∑ a' : β, c_mat i a * c_mat j a' * M_β a a') =
          p8_Mtri (vList[i.1]'(by omega)) (vList[j.1]'(by omega)) := by
        intro i j
        have hlt_b : ∀ k : Fin bList.length, bList[k.1]'k.2 < e' + 1 := by
          intro k
          have hm : bList[k.1]'k.2 ∈ b.1 := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
          have h1 := strictPart_subset_range b hm; rw [Finset.mem_range] at h1; omega
        have hlt_L : ∀ k : Fin L_0.length, L_0[k.1]'k.2 < e' + 1 := by
          intro k
          have hm : L_0[k.1]'k.2 ∈ E_0.1 := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
          have h1 := strictPart_subset_range E_0 hm; rw [Finset.mem_range] at h1; omega
        by_cases hi : i.1 < bList.length <;> by_cases hj : j.1 < bList.length
        · have hvi : vList[i.1]'(by omega) = (1, bList[i.1]'hi) := by
            dsimp only [vList]; rw [List.getElem_append_left (by simp [hi])]; simp
          have hvj : vList[j.1]'(by omega) = (1, bList[j.1]'hj) := by
            dsimp only [vList]; rw [List.getElem_append_left (by simp [hj])]; simp
          rw [hvi, hvj]; simp only [p8_Mtri, ite_true]
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun a' _ => ?_
          by_cases ha : a.1 = 1 <;> by_cases ha' : a'.1 = 1
          · simp [M_β, M_orig, cauchyPairEntry, ha, ha']
          · simp [c_mat, hj, ha']
          · simp [c_mat, hi, ha]
          · simp [c_mat, hi, ha]
        · have hvi : vList[i.1]'(by omega) = (1, bList[i.1]'hi) := by
            dsimp only [vList]; rw [List.getElem_append_left (by simp [hi])]; simp
          have hjL : j.1 - bList.length < L_0.length := by omega
          have hvj : vList[j.1]'(by omega) = (0, L_0[j.1 - bList.length]'hjL) := by
            dsimp only [vList]; rw [List.getElem_append_right (by simp; omega)]; simp
          rw [hvi, hvj]
          let m := L_0[j.1 - bList.length]'hjL
          let q := bList[i.1]'hi
          have hm_lt : m < e' + 1 := hlt_L ⟨j.1 - bList.length, hjL⟩
          have hq_lt : q < e' + 1 := hlt_b ⟨i.1, hi⟩
          have hinner : ∀ a : β, (∑ a' : β, c_mat i a * c_mat j a' * M_β a a') =
              c_mat i a * M_β a (0, ⟨m, hm_lt⟩) := by
            intro a
            rw [Finset.sum_eq_single ((0 : Fin 2), (⟨m, hm_lt⟩ : Fin (e' + 1)))]
            · simp [c_mat, hj, m]
            · intro a' _ hne
              have : c_mat j a' = 0 := by
                dsimp only [c_mat]; rw [dif_neg hj, if_neg]
                rintro ⟨h1, h2⟩; apply hne; exact Prod.ext h1 (Fin.ext h2)
              simp [this]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [Finset.sum_congr rfl fun a _ => hinner a]
          rw [Fintype.sum_prod_type, Fin.sum_univ_two]
          have h0_zero : (∑ x : Fin (e' + 1), c_mat i (0, x) * M_β (0, x) (0, ⟨m, hm_lt⟩)) = 0 :=
            Finset.sum_eq_zero fun x _ => by simp [c_mat, hi]
          rw [h0_zero, zero_add]
          have hsum_eq : (∑ x : Fin (e' + 1), c_mat i (1, x) * M_β (1, x) (0, ⟨m, hm_lt⟩)) =
              p8_delta q m 0 := by
            unfold p8_delta
            let emb : Fin (q + 1) ↪ Fin (e' + 1) :=
              ⟨fun n => ⟨n.1, by have := n.2; omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
            · rw [Finset.sum_map, ← Fin.sum_univ_eq_sum_range]
              refine Finset.sum_congr rfl fun n _ => ?_
              have hle : n.1 ≤ q := by have := n.2; omega
              have hemb : (emb n).1 = n.1 := rfl
              have hc_val : c_mat i (1, emb n) = (Nat.choose q n.1 : ℚ) := by
                change (if hi' : i.1 < bList.length then
                  if (1 : Fin 2) = 1 ∧ (emb n).1 ≤ bList[i.1]'hi' then (Nat.choose (bList[i.1]'hi') (emb n).1 : ℚ) else 0
                  else _) = _
                rw [dif_pos hi, hemb, if_pos ⟨rfl, hle⟩]
              have hM_val : M_β (1, emb n) (0, ⟨m, hm_lt⟩) =
                  (-1 : ℚ) ^ n.1 * (Nat.choose (m + n.1) m : ℚ) := by
                change M_orig (1, n.1) (0, m) = _
                dsimp only [M_orig, cauchyPairEntry, cauchyKernel]
                rw [if_neg (by decide : ((1 : Fin 2) ≠ 0))]
                have hneQ : ((![0, 1] : Fin 2 → ℚ) 1 ≠ (![0, 1] : Fin 2 → ℚ) 0) := by simp
                rw [if_neg hneQ]
                have hsub : ((![0, 1] : Fin 2 → ℚ) 1 - (![0, 1] : Fin 2 → ℚ) 0) = 1 := by simp
                rw [hsub, inv_one, one_pow, mul_one, add_comm n.1 m, Nat.choose_symm_add]
              rw [hc_val, hM_val, Nat.add_zero (m + n.1)]; ring
            · intro x _ hnot
              have hgt : ¬ x.1 ≤ q := by
                intro hle; apply hnot
                exact Finset.mem_map.mpr ⟨⟨x.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
              simp [c_mat, hi, q, hgt]
          rw [hsum_eq]; simp [p8_Mtri, q, m]
        · have hiL : i.1 - bList.length < L_0.length := by omega
          have hvi : vList[i.1]'(by omega) = (0, L_0[i.1 - bList.length]'hiL) := by
            dsimp only [vList]; rw [List.getElem_append_right (by simp; omega)]; simp
          have hvj : vList[j.1]'(by omega) = (1, bList[j.1]'hj) := by
            dsimp only [vList]; rw [List.getElem_append_left (by simp [hj])]; simp
          rw [hvi, hvj]
          let m := L_0[i.1 - bList.length]'hiL
          let q := bList[j.1]'hj
          have hm_lt : m < e' + 1 := hlt_L ⟨i.1 - bList.length, hiL⟩
          have hq_lt : q < e' + 1 := hlt_b ⟨j.1, hj⟩
          have houter : (∑ a : β, ∑ a' : β, c_mat i a * c_mat j a' * M_β a a') =
              ∑ a' : β, c_mat j a' * M_β (0, ⟨m, hm_lt⟩) a' := by
            rw [Finset.sum_eq_single ((0 : Fin 2), (⟨m, hm_lt⟩ : Fin (e' + 1)))]
            · refine Finset.sum_congr rfl fun a' _ => ?_; simp [c_mat, hi, m]
            · intro a _ hne
              have : c_mat i a = 0 := by
                dsimp only [c_mat]; rw [dif_neg hi, if_neg]
                rintro ⟨h1, h2⟩; apply hne; exact Prod.ext h1 (Fin.ext h2)
              exact Finset.sum_eq_zero fun a' _ => by simp [this]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [houter, Fintype.sum_prod_type, Fin.sum_univ_two]
          have h0_zero : (∑ x : Fin (e' + 1), c_mat j (0, x) * M_β (0, ⟨m, hm_lt⟩) (0, x)) = 0 :=
            Finset.sum_eq_zero fun x _ => by simp [c_mat, hj]
          rw [h0_zero, zero_add]
          have hsum_eq : (∑ x : Fin (e' + 1), c_mat j (1, x) * M_β (0, ⟨m, hm_lt⟩) (1, x)) =
              - p8_delta q m 0 := by
            unfold p8_delta
            let emb : Fin (q + 1) ↪ Fin (e' + 1) :=
              ⟨fun n => ⟨n.1, by have := n.2; omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
            · rw [Finset.sum_map, ← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun n _ => ?_
              have hle : n.1 ≤ q := by have := n.2; omega
              have hemb : (emb n).1 = n.1 := rfl
              have hc_val : c_mat j (1, emb n) = (Nat.choose q n.1 : ℚ) := by
                change (if hj' : j.1 < bList.length then
                  if (1 : Fin 2) = 1 ∧ (emb n).1 ≤ bList[j.1]'hj' then (Nat.choose (bList[j.1]'hj') (emb n).1 : ℚ) else 0
                  else _) = _
                rw [dif_pos hj, hemb, if_pos ⟨rfl, hle⟩]
              have hM_val : M_β (0, ⟨m, hm_lt⟩) (1, emb n) =
                  -((-1 : ℚ) ^ n.1 * (Nat.choose (m + n.1) m : ℚ)) := by
                change M_orig (0, m) (1, n.1) = _
                rw [hM_skew (1, n.1) (0, m)]
                congr 1
                dsimp only [M_orig, cauchyPairEntry, cauchyKernel]
                rw [if_neg (by decide : ((1 : Fin 2) ≠ 0))]
                have hneQ : ((![0, 1] : Fin 2 → ℚ) 1 ≠ (![0, 1] : Fin 2 → ℚ) 0) := by simp
                rw [if_neg hneQ]
                have hsub : ((![0, 1] : Fin 2 → ℚ) 1 - (![0, 1] : Fin 2 → ℚ) 0) = 1 := by simp
                rw [hsub, inv_one, one_pow, mul_one, add_comm n.1 m, Nat.choose_symm_add]
              rw [hc_val, hM_val, Nat.add_zero (m + n.1)]; ring
            · intro x _ hnot
              have hgt : ¬ x.1 ≤ q := by
                intro hle; apply hnot
                exact Finset.mem_map.mpr ⟨⟨x.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
              simp [c_mat, hj, q, hgt]
          rw [hsum_eq]; simp [p8_Mtri, q, m]
        · have hiL : i.1 - bList.length < L_0.length := by omega
          have hjL : j.1 - bList.length < L_0.length := by omega
          have hvi : vList[i.1]'(by omega) = (0, L_0[i.1 - bList.length]'hiL) := by
            dsimp only [vList]; rw [List.getElem_append_right (by simp; omega)]; simp
          have hvj : vList[j.1]'(by omega) = (0, L_0[j.1 - bList.length]'hjL) := by
            dsimp only [vList]; rw [List.getElem_append_right (by simp; omega)]; simp
          rw [hvi, hvj]; simp only [p8_Mtri, ite_true]
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun a' _ => ?_
          by_cases ha : a.1 = 0 <;> by_cases ha' : a'.1 = 0
          · simp [M_β, M_orig, cauchyPairEntry, ha, ha']
          · simp [c_mat, hj, ha']
          · simp [c_mat, hi, ha]
          · simp [c_mat, hi, ha]
      -- Now apply `local_conc_step1.2.2.2.1` (multilinearity) to `(M_β, N, c_mat)`!
      have hml := local_conc_step1.2.2.2.1 M_β N c_mat
      have hpf_lhs : pfaffianList p8_Mtri vList =
          pfaffianList (fun i j : Fin N => ∑ a : β, ∑ a' : β, c_mat i a * c_mat j a' * M_β a a')
            (List.finRange N) := by
        have hmap : vList = (List.finRange N).map (fun i : Fin N => vList[i.1]'(by omega)) :=
          List.ext_getElem (by simp [hv_len]) fun i hi1 hi2 => by simp
        rw [hmap, p8_pfaff_map]
        have hM_eq : (fun i j : Fin N => p8_Mtri (vList[i.1]'(by omega)) (vList[j.1]'(by omega))) =
            (fun i j : Fin N => ∑ a : β, ∑ a' : β, c_mat i a * c_mat j a' * M_β a a') := by
          funext i j; exact (hbilin i j).symm
        rw [hM_eq]
      rw [hpf_lhs, hml]
      -- Reindex nonzero terms of `∑ f : Fin N → β` onto `CoeffDom`!
      have hlt_L : ∀ k : Fin L_0.length, L_0[k.1]'k.2 < e' + 1 := by
        intro k
        have hm : L_0[k.1]'k.2 ∈ E_0.1 := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
        have h1 := strictPart_subset_range E_0 hm; rw [Finset.mem_range] at h1; omega
      let embF : CoeffDom ↪ (Fin N → β) :=
        ⟨fun f i =>
          if hi : i.1 < bList.length then ((1 : Fin 2), f.1 ⟨i.1, hi⟩)
          else ((0 : Fin 2), ⟨L_0[i.1 - bList.length]'(by omega), hlt_L ⟨i.1 - bList.length, by omega⟩⟩),
         fun f₁ f₂ heq => Subtype.ext (funext fun i => by
          have h := congrFun heq ⟨i.1, by have := i.2; omega⟩
          dsimp only at h; rw [dif_pos i.2, dif_pos i.2] at h
          exact congrArg Prod.snd h)⟩
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embF))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun f _ => ?_
        -- Compute `∏ i, c_mat i (embF f i)` and `pfaffianList M_β (List.ofFn (embF f))`!
        have hprod_c : (∏ i : Fin N, c_mat i (embF f i)) =
            ∏ i : Fin bList.length, (Nat.choose (bList[i.1]'i.2) (f.1 i).1 : ℚ) := by
          have hsplit := Fin.prod_univ_add (a := bList.length) (b := L_0.length)
            (f := fun i : Fin (bList.length + L_0.length) => c_mat i (embF f i))
          change (∏ i : Fin (bList.length + L_0.length), c_mat i (embF f i)) = _
          rw [hsplit]
          have hright : (∏ j : Fin L_0.length, c_mat (Fin.natAdd bList.length j) (embF f (Fin.natAdd bList.length j))) = 1 :=
            Finset.prod_eq_one fun j _ => by
              have hge : ¬ (Fin.natAdd bList.length j).1 < bList.length := by simp
              have hemb : embF f (Fin.natAdd bList.length j) =
                  ((0 : Fin 2), ⟨L_0[(Fin.natAdd bList.length j).1 - bList.length]'(by simp),
                    hlt_L ⟨(Fin.natAdd bList.length j).1 - bList.length, by simp⟩⟩) := by
                change (if hi : (Fin.natAdd bList.length j).1 < bList.length then _ else _) = _
                rw [dif_neg hge]
              rw [hemb]; dsimp only [c_mat]; rw [dif_neg hge, if_pos ⟨rfl, rfl⟩]
          rw [hright, mul_one]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hlt_i : (Fin.castAdd L_0.length i).1 < bList.length := by simp
          have hemb : embF f (Fin.castAdd L_0.length i) = ((1 : Fin 2), f.1 i) := by
            change (if hi : (Fin.castAdd L_0.length i).1 < bList.length then _ else _) = _
            rw [dif_pos hlt_i]; rfl
          rw [hemb]; dsimp only [c_mat]; rw [dif_pos hlt_i]
          have hle : (f.1 i).1 ≤ bList[(Fin.castAdd L_0.length i).1]'hlt_i := f.2.2 i
          rw [if_pos ⟨rfl, hle⟩]; rfl
        rw [hprod_c]
        -- Evaluate `pfaffianList M_β (List.ofFn (embF f))` via `step1.2d` + `step1.2f`!
        let σ := Classical.choose (p8_list_perm_ofFn_sort bList.length (fun i => (f.1 i).1)
          (fun i j h => f.2.1 (Fin.ext h)))
        have hσ_spec := Classical.choose_spec (p8_list_perm_ofFn_sort bList.length (fun i => (f.1 i).1)
          (fun i j h => f.2.1 (Fin.ext h)))
        have hofFn_split : (List.ofFn (fun i : Fin N => ((embF f i).1, (embF f i).2.1))) =
            List.ofFn (fun i : Fin bList.length => ((1 : Fin 2), (f.1 i).1)) ++
            L_0.map (fun m => ((0 : Fin 2), m)) := by
          refine List.ext_getElem (by simp [N]) fun k hk1 hk2 => ?_
          simp only [List.getElem_ofFn]
          by_cases hk : k < bList.length
          · rw [List.getElem_append_left (by simp [hk])]
            have h1 : embF f ⟨k, by rw [List.length_ofFn] at hk1; exact hk1⟩ = ((1 : Fin 2), f.1 ⟨k, hk⟩) := by
              change (if hi : k < bList.length then _ else _) = _; rw [dif_pos hk]
            rw [h1]; simp
          · rw [List.getElem_append_right (by simp; omega)]
            have hk_lt : k < N := by rw [List.length_ofFn] at hk1; exact hk1
            have h1 : embF f ⟨k, hk_lt⟩ = ((0 : Fin 2), ⟨L_0[k - bList.length]'(by omega),
                hlt_L ⟨k - bList.length, by omega⟩⟩) := by
              change (if hi : k < bList.length then _ else _) = _; rw [dif_neg hk]
            rw [h1]; simp
        have hpf_lift : pfaffianList M_β (List.ofFn (embF f)) =
            pfaffianList M_orig (List.ofFn (fun i : Fin N => ((embF f i).1, (embF f i).2.1))) := by
          have hmap : List.ofFn (fun i : Fin N => ((embF f i).1, (embF f i).2.1)) =
              (List.ofFn (embF f)).map (fun u : β => (u.1, u.2.1)) := by
            rw [List.map_ofFn]; rfl
          rw [hmap, p8_pfaff_map]
        rw [hpf_lift, hofFn_split]
        -- Swap the `1`-block and `0`-block using `step1.2d`!
        rw [local_conc_step1.2.2.2.2.1 M_orig hM_skew]
        -- Sort the `1`-block using `step1.2f` on the full `L_0 ++ b_block` permutation `1 ⊕ σ`!
        let σ_ext : Equiv.Perm (Fin (L_0.length + bList.length)) :=
          finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin L_0.length)) σ).trans finSumFinEquiv)
        have hsign_ext : Equiv.Perm.sign σ_ext = Equiv.Perm.sign σ := by
          have h1 : σ_ext = finSumFinEquiv.permCongr (Equiv.sumCongr (Equiv.refl (Fin L_0.length)) σ) := rfl
          rw [h1, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_refl, one_mul]
        let vVec : Fin (L_0.length + bList.length) → Fin 2 × ℕ := fun i =>
          if hi : i.1 < L_0.length then ((0 : Fin 2), L_0[i.1]'hi)
          else ((1 : Fin 2), (f.1 ⟨i.1 - L_0.length, by omega⟩).1)
        have hvVec_eq : L_0.map (fun m => ((0 : Fin 2), m)) ++
            List.ofFn (fun i : Fin bList.length => ((1 : Fin 2), (f.1 i).1)) = List.ofFn vVec := by
          refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
          simp only [List.getElem_ofFn, vVec]
          by_cases hk : k < L_0.length
          · rw [List.getElem_append_left (by simp [hk])]; simp [hk]
          · rw [List.getElem_append_right (by simp; omega)]; simp [hk]
        have hvVec_perm : List.ofFn (vVec ∘ σ_ext) =
            cauchyVerts (m := ![e', (bPartOf f).1.sum fun n => 2 * n + 1])
              (p8_pairI E_0 (bPartOf f)) := by
          have hcv : cauchyVerts (m := ![e', (bPartOf f).1.sum fun n => 2 * n + 1])
              (p8_pairI E_0 (bPartOf f)) =
              L_0.map (fun m => ((0 : Fin 2), m)) ++
              ((Finset.univ.image (fun i : Fin bList.length => (f.1 i).1)).sort (· ≤ ·)).map
                (fun n => ((1 : Fin 2), n)) := by
            have hfr : List.finRange 2 = [0, 1] := rfl
            simp only [cauchyVerts, hfr, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              L_0, bPartOf, p8_pairI]
          rw [hcv, ← hσ_spec, List.map_ofFn]
          refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
          simp only [List.getElem_ofFn, Function.comp_apply]
          by_cases hk : k < L_0.length
          · rw [List.getElem_append_left (by simp [hk])]
            have hk_lt : k < L_0.length + bList.length := by omega
            have hσk : σ_ext ⟨k, hk_lt⟩ = ⟨k, hk_lt⟩ := by
              dsimp only [σ_ext]
              have h1 : (finSumFinEquiv (m := L_0.length) (n := bList.length)).symm ⟨k, hk_lt⟩ =
                  Sum.inl ⟨k, hk⟩ := by
                rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp [finSumFinEquiv_apply_left])
              rw [Equiv.trans_apply, Equiv.trans_apply, h1]
              exact Fin.ext (by simp [finSumFinEquiv_apply_left])
            rw [hσk]; simp [vVec, hk]
          · rw [List.getElem_append_right (by simp; omega)]
            have hk_lt : k < L_0.length + bList.length := by rw [List.length_ofFn] at hk1; exact hk1
            have hk' : k - L_0.length < bList.length := by omega
            have hσk : σ_ext ⟨k, hk_lt⟩ = ⟨L_0.length + (σ ⟨k - L_0.length, hk'⟩).1, by omega⟩ := by
              dsimp only [σ_ext]
              have h1 : finSumFinEquiv.symm ⟨k, hk_lt⟩ = Sum.inr ⟨k - L_0.length, hk'⟩ := by
                rw [Equiv.symm_apply_eq]
                exact Fin.ext (by simp [finSumFinEquiv_apply_right]; omega)
              rw [Equiv.trans_apply, Equiv.trans_apply, h1]
              exact Fin.ext (by simp [finSumFinEquiv_apply_right])
            rw [hσk]; dsimp only [vVec]; rw [dif_neg (by omega)]; simp [σ]
        have hperm := local_conc_step1.2.2.2.2.2.2 M_orig hM_skew vVec σ_ext
        rw [hvVec_perm, hsign_ext] at hperm
        have hpf_v : pfaffianList M_orig (List.ofFn vVec) =
            (Equiv.Perm.sign σ : ℚ) *
              pfaffianList M_orig (cauchyVerts (m := ![e', (bPartOf f).1.sum fun n => 2 * n + 1])
                (p8_pairI E_0 (bPartOf f))) := by
          have hsign_sq : (Equiv.Perm.sign σ : ℚ) * (Equiv.Perm.sign σ : ℚ) = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          calc pfaffianList M_orig (List.ofFn vVec)
              = ((Equiv.Perm.sign σ : ℚ) * (Equiv.Perm.sign σ : ℚ)) * pfaffianList M_orig (List.ofFn vVec) := by
                rw [hsign_sq, one_mul]
            _ = (Equiv.Perm.sign σ : ℚ) * ((Equiv.Perm.sign σ : ℚ) * pfaffianList M_orig (List.ofFn vVec)) := by ring
            _ = _ := by rw [← hperm]
        rw [hvVec_eq, hpf_v]
        have hlen_mod : (-1 : ℚ) ^ ((List.ofFn (fun i : Fin bList.length => ((1 : Fin 2), (f.1 i).1))).length *
            (L_0.map fun m => ((0 : Fin 2), m)).length) = (-1 : ℚ) ^ (bList.length * e') := by
          simp only [List.length_ofFn, List.length_map]
          have hL0_mod : L_0.length % 2 = e' % 2 := by
            dsimp only [L_0]; rw [Finset.length_sort]; exact p8_fin_card_mod2 E_0
          have hmul_mod : (bList.length * L_0.length) % 2 = (bList.length * e') % 2 := by
            rw [Nat.mul_mod, hL0_mod, ← Nat.mul_mod]
          rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := bList.length * e'), hmul_mod]
        rw [hlen_mod]
        dsimp only [wOf]; ring
      · intro f _ hnot
        -- Either `∏ i, c_mat i (f i) = 0`, or `f` has a duplicate on `< bList.length` so `pfaffianList = 0`!
        by_cases hvalid :
            (∀ i : Fin bList.length, (f ⟨i.1, by omega⟩).1 = 1 ∧ (f ⟨i.1, by omega⟩).2.1 ≤ bList[i.1]'i.2) ∧
            (∀ j : Fin L_0.length, f ⟨bList.length + j.1, by omega⟩ =
              ((0 : Fin 2), ⟨L_0[j.1]'j.2, hlt_L j⟩))
        · -- Then `f` MUST fail injectivity on `< bList.length`, giving a duplicate in `List.ofFn f`!
          have hnot_inj : ¬ Function.Injective (fun i : Fin bList.length => (f ⟨i.1, by omega⟩).2) := by
            intro hinj
            apply hnot
            refine Finset.mem_map.mpr ⟨⟨fun i => (f ⟨i.1, by omega⟩).2, hinj, fun i => (hvalid.1 i).2⟩,
              Finset.mem_univ _, ?_⟩
            funext i
            change (if hi : i.1 < bList.length then ((1 : Fin 2), (f ⟨i.1, by omega⟩).2)
              else ((0 : Fin 2), ⟨L_0[i.1 - bList.length]'(by omega), hlt_L ⟨i.1 - bList.length, by omega⟩⟩)) = f i
            by_cases hi : i.1 < bList.length
            · rw [dif_pos hi]
              exact Prod.ext (hvalid.1 ⟨i.1, hi⟩).1.symm rfl
            · rw [dif_neg hi]
              have h2 := hvalid.2 ⟨i.1 - bList.length, by omega⟩
              have heq_i : (⟨bList.length + (i.1 - bList.length), by omega⟩ : Fin N) = i :=
                Fin.ext (by dsimp; omega)
              rw [heq_i] at h2; exact h2.symm
          unfold Function.Injective at hnot_inj
          push Not at hnot_inj
          obtain ⟨i₁, i₂, heq_val, hne_i⟩ := hnot_inj
          have hdup : f ⟨i₁.1, by omega⟩ = f ⟨i₂.1, by omega⟩ :=
            Prod.ext ((hvalid.1 i₁).1.trans (hvalid.1 i₂).1.symm) heq_val
          have hne_fin : (⟨i₁.1, by omega⟩ : Fin N) ≠ ⟨i₂.1, by omega⟩ :=
            fun h => hne_i (Fin.ext (congrArg (Fin.val (n := N)) h))
          have hMβ_diag : ∀ u, M_β u u = 0 := fun u => hM_diag _
          have hMβ_skew : ∀ u v, M_β v u = - M_β u v := fun u v => hM_skew _ _
          rw [local_conc_step1.2.2.2.2.2.1 M_β hMβ_diag hMβ_skew f hne_fin hdup, mul_zero]
        · rw [Finset.prod_eq_zero_iff.mpr ?_, zero_mul]
          rw [not_and_or] at hvalid
          rcases hvalid with h1 | h2
          · push Not at h1
            obtain ⟨i, hi⟩ := h1
            refine ⟨⟨i.1, by omega⟩, Finset.mem_univ _, ?_⟩
            dsimp only [c_mat]; rw [dif_pos i.2, if_neg]
            rintro ⟨ha, hb⟩; exact absurd hb (not_le.mpr (hi ha))
          · push Not at h2
            obtain ⟨j, hj⟩ := h2
            refine ⟨⟨bList.length + j.1, by omega⟩, Finset.mem_univ _, ?_⟩
            dsimp only [c_mat]; rw [dif_neg (by omega), if_neg]
            rintro ⟨h1, h2'⟩; apply hj
            have hsub : bList.length + j.1 - bList.length = j.1 := by omega
            exact Prod.ext h1 (Fin.ext (by simpa [hsub] using h2'))
    -- Now multiply `hkey E_0` by `(twoPt e' g 0 ∅ x E_0 : ℚ)` and sum over `E_0 : StrictPart e'`!
    have hsum_zero : (∑ E_0 : StrictPart e',
        pfaffianList p8_Mtri (bList.map (fun q => ((1 : Fin 2), q)) ++
          (E_0.1.sort (· ≤ ·)).map (fun m => ((0 : Fin 2), m))) *
        (twoPt e' g 0 ⟨∅, by simp⟩ x E_0 : ℚ)) = 0 := by
      have h1 : (∑ E_0 : StrictPart e',
          pfaffianList p8_Mtri (bList.map (fun q => ((1 : Fin 2), q)) ++
            (E_0.1.sort (· ≤ ·)).map (fun m => ((0 : Fin 2), m))) *
          (twoPt e' g 0 ⟨∅, by simp⟩ x E_0 : ℚ)) =
          ∑ f : CoeffDom, wOf f *
            (∑ E_0 : StrictPart e',
              pfaffianList M_orig
                (cauchyVerts (m := ![e', (bPartOf f).1.sum fun n => 2 * n + 1])
                  (p8_pairI E_0 (bPartOf f))) *
              (twoPt e' g 0 ⟨∅, by simp⟩ x E_0 : ℚ)) := by
        calc _ = ∑ E_0 : StrictPart e', ∑ f : CoeffDom,
              wOf f * (pfaffianList M_orig
                (cauchyVerts (m := ![e', (bPartOf f).1.sum fun n => 2 * n + 1])
                  (p8_pairI E_0 (bPartOf f))) *
                (twoPt e' g 0 ⟨∅, by simp⟩ x E_0 : ℚ)) := by
              refine Finset.sum_congr rfl fun E_0 _ => ?_
              rw [hkey E_0, Finset.sum_mul]
              exact Finset.sum_congr rfl fun f _ => by ring
          _ = _ := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun f _ => by rw [Finset.mul_sum]
      rw [h1]
      refine Finset.sum_eq_zero fun f _ => ?_
      rw [p8_twoPt_zero_orth e' g _ x (bPartOf f) hlt hpar0 (hf_le_sum f), mul_zero]
    -- On the LHS, by `p8_pfaff_Mtri_eq`, ONLY `E_0 = b` survives, with nonzero diagonal factor!
    have hsingle : (∑ E_0 : StrictPart e',
        pfaffianList p8_Mtri (bList.map (fun q => ((1 : Fin 2), q)) ++
          (E_0.1.sort (· ≤ ·)).map (fun m => ((0 : Fin 2), m))) *
        (twoPt e' g 0 ⟨∅, by simp⟩ x E_0 : ℚ)) =
        pfaffianList p8_Mtri (bList.map (fun q => ((1 : Fin 2), q)) ++
          bList.map (fun m => ((0 : Fin 2), m))) *
        (twoPt e' g 0 ⟨∅, by simp⟩ x b : ℚ) := by
      refine Finset.sum_eq_single b (fun E_0 _ hne => ?_) (fun h => (h (Finset.mem_univ _)).elim)
      have hE0_pw := p8_finset_sort_pairwise_lt E_0.1
      have hE0_sum : ((E_0.1.sort (· ≤ ·)).map fun m => 2 * m + 1).sum = e' := by
        have h1 : ((E_0.1.sort (· ≤ ·)).map fun m => 2 * m + 1).sum =
            ∑ m ∈ (E_0.1.sort (· ≤ ·)).toFinset, (2 * m + 1) :=
          (List.sum_toFinset _ (Finset.sort_nodup E_0.1 (· ≤ ·))).symm
        rw [h1, Finset.sort_toFinset]; exact E_0.2
      have hne_list : bList ≠ E_0.1.sort (· ≤ ·) := by
        intro heq; apply hne; apply Subtype.ext
        ext m; rw [← Finset.mem_sort (· ≤ ·), ← Finset.mem_sort (· ≤ ·)]; exact heq ▸ Iff.rfl
      rw [(p8_pfaff_Mtri_eq bList (E_0.1.sort (· ≤ ·)) hb_pw hE0_pw (hb_sum.trans hE0_sum.symm)).1 hne_list,
        zero_mul]
    rw [hsingle] at hsum_zero
    have hdiag_ne : pfaffianList p8_Mtri (bList.map (fun q => ((1 : Fin 2), q)) ++
        bList.map (fun m => ((0 : Fin 2), m))) ≠ 0 :=
      (p8_pfaff_Mtri_eq bList bList hb_pw hb_pw rfl).2 rfl
    exact (mul_eq_zero.mp hsum_zero).resolve_left hdiag_ne

/-! ### Section 2 (Part 8a.2): Zero-Clearing Sphere-`B` Seam Elimination (`seam_elim_B_pure`) -/

private lemma p8_twoPt_prod_zero_of_lt {K : Type} [Field K] {R' m_B E'_B : ℕ}
    (w_B : StrictPartPow (2 * R') m_B) (F_B : StrictPartPow (2 * R') E'_B)
    (hlt : E'_B < m_B) :
    (∏ sp' : Fin (2 * R'),
      (Classical.choose cauchy_cluster_fusion
        (∑ i ∈ F_B.1 sp', (2 * i + 1)) (∑ i ∈ w_B.1 sp', (2 * i + 1)) 0
        ⟨∅, by simp⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) = 0 := by
  have hex : ∃ sp' : Fin (2 * R'),
      (∑ i ∈ F_B.1 sp', (2 * i + 1)) < (∑ i ∈ w_B.1 sp', (2 * i + 1)) := by
    by_contra hall; push Not at hall
    have hle : m_B ≤ E'_B := by
      rw [← w_B.2, ← F_B.2]; exact Finset.sum_le_sum fun sp' _ => hall sp'
    omega
  obtain ⟨sp', hsp'⟩ := hex
  refine Finset.prod_eq_zero (Finset.mem_univ sp') ?_
  rw [part8a_twoPt_zero_lt _ _ _ _ hsp']; simp

private lemma p8_twoPt_prod_zero_of_odd {K : Type} [Field K] {R' m_B E'_B : ℕ}
    (w_B : StrictPartPow (2 * R') m_B) (F_B : StrictPartPow (2 * R') E'_B)
    (hodd : (E'_B + m_B) % 2 = 1) :
    (∏ sp' : Fin (2 * R'),
      (Classical.choose cauchy_cluster_fusion
        (∑ i ∈ F_B.1 sp', (2 * i + 1)) (∑ i ∈ w_B.1 sp', (2 * i + 1)) 0
        ⟨∅, by simp⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) = 0 := by
  have hex : ∃ sp' : Fin (2 * R'),
      ((∑ i ∈ F_B.1 sp', (2 * i + 1)) + (∑ i ∈ w_B.1 sp', (2 * i + 1)) + 0) % 2 = 1 := by
    by_contra hall; push Not at hall
    have hev : ∀ sp' : Fin (2 * R'),
        ((∑ i ∈ F_B.1 sp', (2 * i + 1)) + (∑ i ∈ w_B.1 sp', (2 * i + 1))) % 2 = 0 := fun sp' => by
      have := hall sp'; omega
    have hsum : (E'_B + m_B) % 2 = 0 := by
      rw [← F_B.2, ← w_B.2, ← Finset.sum_add_distrib]
      have hdiv : ∀ (s : Finset (Fin (2 * R'))) (f : Fin (2 * R') → ℕ),
          (∀ x ∈ s, f x % 2 = 0) → (∑ x ∈ s, f x) % 2 = 0 := by
        intro s f hf; induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          have h1 := hf a (Finset.mem_insert_self _ _)
          have h2 := ih fun x hx => hf x (Finset.mem_insert_of_mem hx); omega
      exact hdiv Finset.univ _ fun sp' _ => hev sp'
    omega
  obtain ⟨sp', hsp'⟩ := hex
  refine Finset.prod_eq_zero (Finset.mem_univ sp') ?_
  rw [local_conc_step3.2.1 _ _ _ _ _ _ hsp']; simp

private lemma p8_twoPt_twin_of_prod_ne_zero {K : Type} [Field K] {R' m_B E'_B : ℕ}
    (w_B : StrictPartPow (2 * R') m_B)
    (htwin_w : ∀ r : Fin R',
      (∑ i ∈ w_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
      (∑ i ∈ w_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2)
    (F_B : StrictPartPow (2 * R') E'_B)
    (hnot : ¬ ∀ r : Fin R',
      (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
      (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) :
    (∏ sp' : Fin (2 * R'),
      (Classical.choose cauchy_cluster_fusion (∑ i ∈ F_B.1 sp', (2 * i + 1))
        (∑ i ∈ w_B.1 sp', (2 * i + 1)) 0 ⟨∅, by simp⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) = 0 := by
  push Not at hnot
  obtain ⟨r, hr⟩ := hnot
  have hw := htwin_w r
  have hodd : ((∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) +
      (∑ i ∈ w_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) + 0) % 2 = 1 ∨
      ((∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) +
      (∑ i ∈ w_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) + 0) % 2 = 1 := by omega
  rcases hodd with h | h
  · refine Finset.prod_eq_zero (Finset.mem_univ ⟨2 * r.1, by omega⟩) ?_
    rw [local_conc_step3.2.1 _ _ _ _ _ _ h]; simp
  · refine Finset.prod_eq_zero (Finset.mem_univ ⟨2 * r.1 + 1, by omega⟩) ?_
    rw [local_conc_step3.2.1 _ _ _ _ _ _ h]; simp

private lemma p8_pfaff_restrict {K : Type} [Field K] {S : ℕ} (ζ : Fin S → K)
    (active : Finset (Fin S)) (eAct : active ≃ Fin active.card)
    (m : Fin S → ℕ) (I : ∀ w : Fin S, StrictPart (m w))
    (hsupp : ∀ w : Fin S, w ∉ active → m w = 0)
    (hmon : ∀ a b : active, a.1 < b.1 → (eAct a).1 < (eAct b).1) :
    pfaffianList (cauchyPairEntry ζ) (cauchyVerts I) =
    pfaffianList (cauchyPairEntry (fun i => ζ (eAct.symm i).1))
      (cauchyVerts (m := fun i => m (eAct.symm i).1) (fun i => I (eAct.symm i).1)) := by
  have hzero_I : ∀ w : Fin S, w ∉ active → (I w).1 = ∅ := by
    intro w hw
    have htot : ∑ i ∈ (I w).1, (2 * i + 1) = 0 := (I w).2.trans (hsupp w hw)
    by_contra hne; obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have := Finset.single_le_sum (f := fun j => 2 * j + 1) (fun _ _ => Nat.zero_le _) hx; omega
  let f : Fin active.card × ℕ → Fin S × ℕ := fun p => ((eAct.symm p.1).1, p.2)
  have hlist_eq : cauchyVerts I = (cauchyVerts (m := fun i => m (eAct.symm i).1)
      (fun i => I (eAct.symm i).1)).map f := by
    have hsort : (List.finRange S).filter (fun w => decide (w ∈ active)) =
        (List.finRange active.card).map (fun i => (eAct.symm i).1) := by
      have hperm : ((List.finRange S).filter (fun w => decide (w ∈ active))).Perm
          ((List.finRange active.card).map (fun i => (eAct.symm i).1)) := by
        refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr ?_
        · exact (List.nodup_finRange S).filter _
        · exact (List.nodup_finRange _).map (fun a b h => eAct.symm.injective (Subtype.ext h))
        · intro w; simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
          constructor
          · intro hw; exact ⟨eAct ⟨w, hw⟩, by simp⟩
          · rintro ⟨i, rfl⟩; exact (eAct.symm i).2
      have hpw1 : ((List.finRange S).filter (fun w => decide (w ∈ active))).Pairwise (· < ·) :=
        (List.pairwise_lt_finRange S).filter _
      have hpw2 : ((List.finRange active.card).map (fun i => (eAct.symm i).1)).Pairwise (· < ·) := by
        rw [List.pairwise_map]
        refine (List.pairwise_lt_finRange active.card).imp fun {a b} hab => ?_
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hlt
        · exact (ne_of_lt hab) (eAct.symm.injective (Subtype.ext heq)).symm
        · have h1 := hmon (eAct.symm b) (eAct.symm a) hlt
          simp only [Equiv.apply_symm_apply] at h1; exact not_lt_of_gt hab h1
      exact hperm.eq_of_pairwise' hpw1 hpw2
    unfold cauchyVerts
    have hfilt : (List.finRange S).flatMap (fun s => ((I s).1.sort (· ≤ ·)).map fun g => (s, g)) =
        ((List.finRange S).filter (fun w => decide (w ∈ active))).flatMap
          (fun s => ((I s).1.sort (· ≤ ·)).map fun g => (s, g)) := by
      have hgen : ∀ l : List (Fin S),
          l.flatMap (fun s => ((I s).1.sort (· ≤ ·)).map fun g => (s, g)) =
          (l.filter (fun w => decide (w ∈ active))).flatMap
            (fun s => ((I s).1.sort (· ≤ ·)).map fun g => (s, g)) := by
        intro l; induction l with
        | nil => simp
        | cons a rest ih =>
          by_cases ha : a ∈ active
          · simp [ha, ih]
          · simp [ha, hzero_I a ha, ih]
      exact hgen _
    rw [hfilt, hsort, List.flatMap_map, List.map_flatMap]
    congr 1; funext i; rw [List.map_map]; rfl
  rw [hlist_eq, p8_pfaff_map]
  have hM_eq : (fun x y : Fin active.card × ℕ => cauchyPairEntry ζ (f x) (f y)) =
      cauchyPairEntry (fun i => ζ (eAct.symm i).1) := by
    funext x y
    simp only [cauchyPairEntry, f]
    have hiff : (eAct.symm x.1).1 = (eAct.symm y.1).1 ↔ x.1 = y.1 :=
      ⟨fun h => eAct.symm.injective (Subtype.ext h), fun h => by rw [h]⟩
    by_cases h : x.1 = y.1
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (hiff.not.mpr h), if_neg h]
  rw [hM_eq]

/-- **Part (8a.2):** Zero-clearing Sphere-`B` seam elimination (`bCleared = {e_seam}`). -/
private lemma part8a_seam_elim_B_pure (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
    (S : ℕ) (ζ : Fin S → K) (hζ : Function.Injective ζ)
    (activeB : Finset (Fin S)) (e_seam o_c : Fin S)
    (he : e_seam ∈ activeB) (ho : o_c ∈ activeB) (hne : e_seam ≠ o_c)
    (R' m_B E'_B : ℕ) (E_B : Fin S → ℕ)
    (hEB_e : E_B e_seam = 0) (hsupp : ∀ u : Fin S, u ∉ activeB → E_B u = 0) :
    let twoPt := Classical.choose cauchy_cluster_fusion
    let E_tot := ∑ u ∈ activeB, E_B u
    ∃ (bValid : Fin S → Fin (E_tot + 3 * m_B + 1) → Bool)
      (bCoeff : Fin S → Fin (E_tot + 3 * m_B + 1) → K),
      (∀ (u : Fin S) (e' : Fin (E_tot + 3 * m_B + 1)), bValid u e' = true →
        let E''_B : Fin S → ℕ := fun w => if w = u then e'.1 else E_B w
        u ∈ activeB.erase e_seam ∧
        E''_B e_seam = 0 ∧
        (∀ w : Fin S, w ∉ activeB → E''_B w = 0) ∧
        (∀ c_w : ℕ, 3 ≤ c_w →
          E''_B o_c + c_w * (∑ w ∈ activeB.erase o_c, E''_B w) ≤
            E_B o_c + c_w * (∑ w ∈ activeB.erase o_c, E_B w) + c_w * m_B)) ∧
      ∀ (I_B : ∀ u : Fin S, StrictPartPow (2 * R') (E_B u))
        (w_B : StrictPartPow (2 * R') m_B),
        (∀ (u : Fin S) (r : Fin R'),
          (∑ i ∈ (I_B u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
          (∑ i ∈ (I_B u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
        (∀ r : Fin R',
          (∑ i ∈ w_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
          (∑ i ∈ w_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
        (∑ F_B : StrictPartPow (2 * R') E'_B,
          if ∀ r : Fin R',
              (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
              (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
            (∏ sp' : Fin (2 * R'),
              (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1))
                (∑ i ∈ w_B.1 sp', (2 * i + 1)) 0
                ⟨∅, by simp⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
            (∏ sp' : Fin (2 * R'),
              pfaffianList (cauchyPairEntry ζ)
                (cauchyVerts
                  (m := fun w => if w = e_seam then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                    else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                  (fun w => if hw : w = e_seam then ⟨F_B.1 sp', by simp [hw]⟩
                    else ⟨(I_B w).1 sp', by simp [hw]⟩)))
          else 0) =
        ∑ u ∈ activeB.erase e_seam,
          ∑ e' : Fin (E_tot + 3 * m_B + 1),
            if bValid u e' = true then
              bCoeff u e' *
              (∑ F_out : StrictPartPow (2 * R') e'.1,
                if ∀ r : Fin R',
                    (∑ i ∈ F_out.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                    (∑ i ∈ F_out.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                  (∏ sp' : Fin (2 * R'),
                    (twoPt (∑ i ∈ F_out.1 sp', (2 * i + 1))
                      (∑ i ∈ w_B.1 sp', (2 * i + 1))
                      (∑ i ∈ (I_B u).1 sp', (2 * i + 1))
                      ⟨(I_B u).1 sp', rfl⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_out.1 sp', rfl⟩ : K)) *
                  (∏ sp' : Fin (2 * R'),
                    pfaffianList (cauchyPairEntry ζ)
                      (cauchyVerts
                        (m := fun w => if w = u then ∑ i ∈ F_out.1 sp', (2 * i + 1)
                          else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                        (fun w => if hw : w = u then ⟨F_out.1 sp', by simp [hw]⟩
                          else ⟨(I_B w).1 sp', by simp [hw]⟩)))
                else 0)
            else 0 := by
  intro twoPt E_tot
  by_cases hlt : E'_B < m_B
  · refine ⟨fun _ _ => false, fun _ _ => 0, fun _ _ h => by simp at h, ?_⟩
    intro I_B w_B _ _
    simp only [Bool.false_eq_true, ite_false, Finset.sum_const_zero]
    exact Finset.sum_eq_zero fun F_B _ => by
      split_ifs
      · rw [p8_twoPt_prod_zero_of_lt w_B F_B hlt, zero_mul]
      · rfl
  · by_cases hpar : (E'_B + m_B) % 2 = 1
    · refine ⟨fun _ _ => false, fun _ _ => 0, fun _ _ h => by simp at h, ?_⟩
      intro I_B w_B _ _
      simp only [Bool.false_eq_true, ite_false, Finset.sum_const_zero]
      exact Finset.sum_eq_zero fun F_B _ => by
        split_ifs
        · rw [p8_twoPt_prod_zero_of_odd w_B F_B hpar, zero_mul]
        · rfl
    · have hle : m_B ≤ E'_B := by omega
      have hJ0_eq : E'_B = 0 + m_B + 2 * ((E'_B - m_B) / 2) := by omega
      let eAct : activeB ≃ Fin activeB.card := (activeB.orderIsoOfFin rfl).toEquiv.symm
      have heAct_mon : ∀ a b : activeB, a.1 < b.1 → (eAct a).1 < (eAct b).1 :=
        fun a b hab => (activeB.orderIsoOfFin rfl).symm.strictMono hab
      let t_act : Fin activeB.card → K := fun i => ζ (eAct.symm i).1
      have ht_inj : Function.Injective t_act := fun a b h => eAct.symm.injective (Subtype.ext (hζ h))
      let i_e : Fin activeB.card := eAct ⟨e_seam, he⟩
      let i_o : Fin activeB.card := eAct ⟨o_c, ho⟩
      have hio_ne : i_o ≠ i_e := fun h => hne (congrArg Subtype.val (eAct.injective h.symm))
      let seams_act : Finset (Fin activeB.card) := {i_e}
      have hi_e_mem : i_e ∈ seams_act := Finset.mem_singleton_self _
      have hi_o_nmem : i_o ∉ seams_act := by simp [seams_act, hio_ne]
      let L_A : ℕ := m_B + 1
      let J_0 : ℕ := (E'_B - m_B) / 2
      obtain ⟨w_arr, hw_arr⟩ := local_conc_step3.2.2.2 K activeB.card t_act ht_inj i_e i_o hio_ne
        seams_act hi_e_mem hi_o_nmem L_A (by omega) J_0
      let J_max_arr : Fin activeB.card → ℤ := fun u =>
        if u = i_o then (seams_act.card * (L_A - 1) : ℤ)
        else if u ∈ seams_act then -(L_A : ℤ) else -1
      let bValid : Fin S → Fin (E_tot + 3 * m_B + 1) → Bool := fun u e' =>
        if hu : u ∈ activeB then
          let iu := eAct ⟨u, hu⟩
          decide (u ≠ e_seam ∧
            (e'.1 : ℤ) ≤ (E_B u + m_B : ℤ) + 2 * J_max_arr iu ∧
            e'.1 % 2 = (E_B u + m_B) % 2)
        else false
      let bCoeff : Fin S → Fin (E_tot + 3 * m_B + 1) → K := fun u e' =>
        if hu : u ∈ activeB then
          w_arr (eAct ⟨u, hu⟩) (((e'.1 : ℤ) - (E_B u + m_B : ℤ)) / 2)
        else 0
      refine ⟨bValid, bCoeff, ?_, ?_⟩
      · -- Validity & weighted potential inequality (`3 ≤ c_w`)
        intro u e' hvld E''_B
        by_cases hu : u ∈ activeB
        · dsimp only [bValid] at hvld; rw [dif_pos hu, decide_eq_true_eq] at hvld
          obtain ⟨hue, hle_J, _⟩ := hvld
          have hu_er : u ∈ activeB.erase e_seam := Finset.mem_erase.mpr ⟨hue, hu⟩
          have hE_e : E''_B e_seam = 0 := by dsimp only [E''_B]; rw [if_neg hue.symm, hEB_e]
          have hsupp' : ∀ w, w ∉ activeB → E''_B w = 0 := fun w hw => by
            dsimp only [E''_B]; rw [if_neg (fun h : w = u => hw (h ▸ hu)), hsupp w hw]
          refine ⟨hu_er, hE_e, hsupp', ?_⟩
          intro c_w hcw
          by_cases huo : u = o_c
          · subst huo
            have hiu : eAct ⟨u, hu⟩ = i_o := rfl
            have hJ : J_max_arr (eAct ⟨u, hu⟩) = (m_B : ℤ) := by
              dsimp only [J_max_arr]; rw [hiu, if_pos rfl]; simp [seams_act, L_A]
            have hE_o : e'.1 ≤ E_B u + 3 * m_B := by omega
            have hsum_eq : (∑ w ∈ activeB.erase u, E''_B w) = ∑ w ∈ activeB.erase u, E_B w :=
              Finset.sum_congr rfl fun w hw => by dsimp only [E''_B]; rw [if_neg (Finset.ne_of_mem_erase hw)]
            have h1 : E''_B u = e'.1 := if_pos rfl
            rw [h1, hsum_eq]
            have h3m : 3 * m_B ≤ c_w * m_B := Nat.mul_le_mul_right m_B hcw
            omega
          · have hiu_o : eAct ⟨u, hu⟩ ≠ i_o := fun h => huo (congrArg Subtype.val (eAct.injective h))
            have hiu_e : eAct ⟨u, hu⟩ ∉ seams_act := by
              simp [seams_act]; exact fun h => hue (congrArg Subtype.val (eAct.injective h))
            have hJ : J_max_arr (eAct ⟨u, hu⟩) = -1 := by
              dsimp only [J_max_arr]; rw [if_neg hiu_o, if_neg hiu_e]
            have hE_u : e'.1 ≤ E_B u + m_B := by omega
            have hu_mem : u ∈ activeB.erase o_c := Finset.mem_erase.mpr ⟨huo, hu⟩
            have hEo_eq : E''_B o_c = E_B o_c := if_neg (Ne.symm huo)
            have hsum_er : (∑ w ∈ activeB.erase o_c, E''_B w) + E_B u =
                (∑ w ∈ activeB.erase o_c, E_B w) + e'.1 := by
              rw [← Finset.add_sum_erase _ _ hu_mem, ← Finset.add_sum_erase _ E_B hu_mem]
              have hrest : (∑ w ∈ (activeB.erase o_c).erase u, E''_B w) =
                  ∑ w ∈ (activeB.erase o_c).erase u, E_B w :=
                Finset.sum_congr rfl fun w hw => by dsimp only [E''_B]; rw [if_neg (Finset.ne_of_mem_erase hw)]
              have h1 : E''_B u = e'.1 := if_pos rfl
              rw [h1, hrest]; omega
            have hsum_le : (∑ w ∈ activeB.erase o_c, E''_B w) ≤ (∑ w ∈ activeB.erase o_c, E_B w) + m_B := by omega
            have hmul := Nat.mul_le_mul_left c_w hsum_le
            rw [Nat.mul_add] at hmul
            rw [hEo_eq]; omega
        · dsimp only [bValid] at hvld; rw [dif_neg hu] at hvld; cases hvld
      · -- Exact algebraic identity via `hw_arr` (`step3.3d`)
        intro I_B w_B htwin_I htwin_w
        have hLHS_drop : (∑ F_B : StrictPartPow (2 * R') E'_B,
            if ∀ r : Fin R',
                (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
              (∏ sp' : Fin (2 * R'),
                (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1)) (∑ i ∈ w_B.1 sp', (2 * i + 1)) 0
                  ⟨∅, by simp⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
              (∏ sp' : Fin (2 * R'),
                pfaffianList (cauchyPairEntry ζ)
                  (cauchyVerts
                    (m := fun w => if w = e_seam then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                      else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                    (fun w => if hw : w = e_seam then ⟨F_B.1 sp', by simp [hw]⟩
                      else ⟨(I_B w).1 sp', by simp [hw]⟩)))
            else 0) =
            ∑ F_B : StrictPartPow (2 * R') E'_B,
              (∏ sp' : Fin (2 * R'),
                (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1)) (∑ i ∈ w_B.1 sp', (2 * i + 1)) 0
                  ⟨∅, by simp⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
              (∏ sp' : Fin (2 * R'),
                pfaffianList (cauchyPairEntry ζ)
                  (cauchyVerts
                    (m := fun w => if w = e_seam then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                      else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                    (fun w => if hw : w = e_seam then ⟨F_B.1 sp', by simp [hw]⟩
                      else ⟨(I_B w).1 sp', by simp [hw]⟩))) := by
          refine Finset.sum_congr rfl fun F_B _ => ?_
          split_ifs with htp
          · rfl
          · rw [p8_twoPt_twin_of_prod_ne_zero w_B htwin_w F_B htp, zero_mul]
        rw [hLHS_drop]
        let E_act : Fin activeB.card → ℕ := fun i => E_B (eAct.symm i).1
        let I_act : ∀ i : Fin activeB.card, StrictPartPow (2 * R') (E_act i) := fun i => I_B (eAct.symm i).1
        have hE_old_eq : E_act i_e + m_B + 2 * J_0 = E'_B := by
          dsimp only [E_act, i_e]; rw [Equiv.symm_apply_apply]; dsimp only; rw [hEB_e]; exact hJ0_eq.symm
        have hK := hw_arr R' E_act m_B I_act w_B (fun i r => htwin_I (eAct.symm i).1 r) htwin_w
        have hIe0 : ∀ sp' : Fin (2 * R'), (I_act i_e).1 sp' = ∅ := by
          intro sp'
          have htot : ∑ s : Fin (2 * R'), ∑ i ∈ (I_act i_e).1 s, (2 * i + 1) = 0 := by
            rw [(I_act i_e).2]; dsimp only [E_act, i_e]; rw [Equiv.symm_apply_apply]; exact hEB_e
          have h0 : ∑ i ∈ (I_act i_e).1 sp', (2 * i + 1) = 0 := by
            have hle' := Finset.single_le_sum (f := fun s => ∑ i ∈ (I_act i_e).1 s, (2 * i + 1))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ sp'); omega
          by_contra hne'; obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne'
          have := Finset.single_le_sum (f := fun i => 2 * i + 1) (fun _ _ => Nat.zero_le _) hx; omega
        have hLHS_eq : (∑ F_B : StrictPartPow (2 * R') E'_B,
            (∏ sp' : Fin (2 * R'),
              (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1)) (∑ i ∈ w_B.1 sp', (2 * i + 1)) 0
                ⟨∅, by simp⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
            (∏ sp' : Fin (2 * R'),
              pfaffianList (cauchyPairEntry ζ)
                (cauchyVerts
                  (m := fun w => if w = e_seam then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                    else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                  (fun w => if hw : w = e_seam then ⟨F_B.1 sp', by simp [hw]⟩
                    else ⟨(I_B w).1 sp', by simp [hw]⟩)))) =
            ∑ a : StrictPartPow (2 * R') (E_act i_e + m_B + 2 * J_0),
              (∏ sp' : Fin (2 * R'),
                (twoPt (∑ i ∈ a.1 sp', (2 * i + 1)) (∑ i ∈ w_B.1 sp', (2 * i + 1))
                  (∑ i ∈ (I_act i_e).1 sp', (2 * i + 1))
                  ⟨(I_act i_e).1 sp', rfl⟩ ⟨w_B.1 sp', rfl⟩ ⟨a.1 sp', rfl⟩ : K)) *
              (∏ sp' : Fin (2 * R'),
                pfaffianList (cauchyPairEntry t_act)
                  (cauchyVerts
                    (m := fun w => if w = i_e then ∑ i ∈ a.1 sp', (2 * i + 1)
                      else ∑ i ∈ (I_act w).1 sp', (2 * i + 1))
                    (fun w => if hw : w = i_e then ⟨a.1 sp', by simp [hw]⟩
                      else ⟨(I_act w).1 sp', by simp [hw]⟩))) := by
          have hgen : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂),
              (∑ F_B : StrictPartPow (2 * R') n₁,
                (∏ sp' : Fin (2 * R'),
                  (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1)) (∑ i ∈ w_B.1 sp', (2 * i + 1)) 0
                    ⟨∅, by simp⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
                (∏ sp' : Fin (2 * R'),
                  pfaffianList (cauchyPairEntry ζ)
                    (cauchyVerts
                      (m := fun w => if w = e_seam then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                        else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                      (fun w => if hw : w = e_seam then ⟨F_B.1 sp', by simp [hw]⟩
                        else ⟨(I_B w).1 sp', by simp [hw]⟩)))) =
              ∑ a : StrictPartPow (2 * R') n₂,
                (∏ sp' : Fin (2 * R'),
                  (twoPt (∑ i ∈ a.1 sp', (2 * i + 1)) (∑ i ∈ w_B.1 sp', (2 * i + 1))
                    (∑ i ∈ (I_act i_e).1 sp', (2 * i + 1))
                    ⟨(I_act i_e).1 sp', rfl⟩ ⟨w_B.1 sp', rfl⟩ ⟨a.1 sp', rfl⟩ : K)) *
                (∏ sp' : Fin (2 * R'),
                  pfaffianList (cauchyPairEntry t_act)
                    (cauchyVerts
                      (m := fun w => if w = i_e then ∑ i ∈ a.1 sp', (2 * i + 1)
                        else ∑ i ∈ (I_act w).1 sp', (2 * i + 1))
                      (fun w => if hw : w = i_e then ⟨a.1 sp', by simp [hw]⟩
                        else ⟨(I_act w).1 sp', by simp [hw]⟩))) := by
            rintro n _ rfl
            refine Finset.sum_congr rfl fun a _ => congrArg₂ (· * ·) ?_ ?_
            · refine Finset.prod_congr rfl fun sp' _ => ?_
              have h0 := hIe0 sp'
              have hgen_pt : ∀ (s : Finset ℕ), s = ∅ →
                  twoPt (∑ i ∈ a.1 sp', (2 * i + 1)) (∑ i ∈ w_B.1 sp', (2 * i + 1)) 0
                    ⟨∅, by simp⟩ ⟨w_B.1 sp', rfl⟩ ⟨a.1 sp', rfl⟩ =
                  twoPt (∑ i ∈ a.1 sp', (2 * i + 1)) (∑ i ∈ w_B.1 sp', (2 * i + 1))
                    (∑ i ∈ s, (2 * i + 1)) ⟨s, rfl⟩ ⟨w_B.1 sp', rfl⟩ ⟨a.1 sp', rfl⟩ := by
                rintro _ rfl; simp
              exact congrArg Int.cast (hgen_pt ((I_act i_e).1 sp') h0)
            · refine Finset.prod_congr rfl fun sp' _ => ?_
              rw [p8_pfaff_restrict ζ activeB eAct _ _ (fun w hw => by
                rw [if_neg (fun h : w = e_seam => hw (h ▸ he))]
                have htot := (I_B w).2; have hE0 := hsupp w hw
                have hle' := Finset.single_le_sum (f := fun s => ∑ i ∈ (I_B w).1 s, (2 * i + 1))
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ sp'); omega) heAct_mon]
              congr 1; unfold cauchyVerts; congr 1; funext i
              have hiff : (eAct.symm i).1 = e_seam ↔ i = i_e :=
                ⟨fun h => (Equiv.symm_apply_eq eAct).mp (Subtype.ext h), fun h => by rw [h]; simp [i_e]⟩
              by_cases hi : i = i_e
              · subst hi; simp [hiff.mpr rfl]
              · simp [hi, hiff.not.mpr hi, I_act]
          exact hgen E'_B (E_act i_e + m_B + 2 * J_0) hE_old_eq.symm
        rw [hLHS_eq, hK]
        -- Match the `Fin activeB.card` sum on RHS of `hK` with `activeB.erase e_seam`!
        symm
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.erase i_e))]
        · refine Finset.sum_nbij (fun u => if hu : u ∈ activeB then eAct ⟨u, hu⟩ else i_e) ?_ ?_ ?_ ?_
          · intro u hu
            have hu' := Finset.mem_erase.mp hu
            rw [dif_pos hu'.2]
            exact Finset.mem_erase.mpr ⟨fun h => hu'.1 (congrArg Subtype.val (eAct.injective h)), Finset.mem_univ _⟩
          · intro u₁ hu₁ u₂ hu₂ heq
            simp only [Finset.mem_coe, Finset.mem_erase] at hu₁ hu₂
            dsimp only at heq; rw [dif_pos hu₁.2, dif_pos hu₂.2] at heq
            exact congrArg Subtype.val (eAct.injective heq)
          · intro i hi
            simp only [Finset.mem_coe, Finset.mem_erase] at hi
            refine ⟨(eAct.symm i).1, Finset.mem_erase.mpr ⟨fun h => hi.1 ((Equiv.symm_apply_eq eAct).mp (Subtype.ext h)), (eAct.symm i).2⟩, ?_⟩
            dsimp only; rw [dif_pos (eAct.symm i).2]; simp
          · intro u hu_er
            have hu := (Finset.mem_erase.mp hu_er).2
            have hue := (Finset.mem_erase.mp hu_er).1
            dsimp only; rw [dif_pos hu]
            let iu := eAct ⟨u, hu⟩
            have hEu : E_act iu = E_B u := by simp [E_act, iu]
            have hB_le : Int.toNat ((E_act iu + m_B : ℤ) + 2 * J_max_arr iu) ≤ E_tot + 3 * m_B := by
              have hEu_le : E_B u ≤ E_tot := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hu
              have hJ_le : J_max_arr iu ≤ (m_B : ℤ) := by
                dsimp only [J_max_arr, seams_act, L_A]
                split_ifs
                · simp
                · omega
                · omega
              rw [hEu]; omega
            let emb : Fin (Int.toNat ((E_act iu + m_B : ℤ) + 2 * J_max_arr iu) + 1) ↪
                Fin (E_tot + 3 * m_B + 1) :=
              ⟨fun e' => ⟨e'.1, by have := e'.2; omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
            · rw [Finset.sum_map]
              refine Finset.sum_congr rfl fun E'_A _ => ?_
              have hcond_iff : (bValid u (emb E'_A) = true) ↔
                  ((E'_A.1 : ℤ) ≤ (E_act iu + m_B : ℤ) + 2 * J_max_arr iu ∧ E'_A.1 % 2 = (E_act iu + m_B) % 2) := by
                simp only [bValid, hu, dif_pos, decide_eq_true_eq, hue, ne_eq, not_false_eq_true, true_and, hEu, iu]
                rfl
              by_cases hc : bValid u (emb E'_A) = true
              · rw [if_pos hc, if_pos (hcond_iff.mp hc)]
                congr 1
                · dsimp only [bCoeff, emb]; rw [dif_pos hu]
                  exact congrArg (w_arr (eAct ⟨u, hu⟩))
                    (congrArg (fun n : ℕ => ((E'_A.1 : ℤ) - (n + m_B : ℤ)) / 2) hEu.symm)
                · refine Finset.sum_congr rfl fun F_out _ => ?_
                  by_cases htp : ∀ r : Fin R',
                      (∑ i ∈ F_out.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                      (∑ i ∈ F_out.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2
                  · rw [if_pos htp, if_pos htp]
                    congr 1
                    · refine Finset.prod_congr rfl fun sp' _ => ?_
                      have hgen_pt : ∀ (X : StrictPartPow (2 * R') (E_B u)) (Y : StrictPartPow (2 * R') (E_act iu)),
                          X.1 = Y.1 →
                          twoPt (∑ i ∈ F_out.1 sp', (2 * i + 1)) (∑ i ∈ w_B.1 sp', (2 * i + 1))
                            (∑ i ∈ X.1 sp', (2 * i + 1)) ⟨X.1 sp', rfl⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_out.1 sp', rfl⟩ =
                          twoPt (∑ i ∈ F_out.1 sp', (2 * i + 1)) (∑ i ∈ w_B.1 sp', (2 * i + 1))
                            (∑ i ∈ Y.1 sp', (2 * i + 1)) ⟨Y.1 sp', rfl⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_out.1 sp', rfl⟩ := by
                        intro X Y hXY; rw [hXY]
                      exact congrArg Int.cast (hgen_pt (I_B u) (I_act iu) (by
                        have hsub : (eAct.symm iu).1 = u := congrArg Subtype.val (eAct.symm_apply_apply ⟨u, hu⟩)
                        have hf : ∀ w₁ w₂ : Fin S, w₁ = w₂ → (I_B w₁).1 = (I_B w₂).1 := by rintro _ _ rfl; rfl
                        exact hf u (eAct.symm iu).1 hsub.symm))
                    · refine Finset.prod_congr rfl fun sp' _ => ?_
                      rw [p8_pfaff_restrict ζ activeB eAct _ _ (fun w hw => by
                        rw [if_neg (fun h : w = u => hw (h ▸ hu))]
                        have htot := (I_B w).2; have hE0 := hsupp w hw
                        have hle' := Finset.single_le_sum (f := fun s => ∑ i ∈ (I_B w).1 s, (2 * i + 1))
                          (fun _ _ => Nat.zero_le _) (Finset.mem_univ sp'); omega) heAct_mon]
                      congr 1; unfold cauchyVerts; congr 1; funext i
                      have hiff_u : (eAct.symm i).1 = u ↔ i = iu :=
                        ⟨fun h => (Equiv.symm_apply_eq eAct).mp (Subtype.ext h), fun h => by rw [h]; simp [iu]⟩
                      by_cases hi : i = iu
                      · subst hi; simp [iu]
                      · have hne_u : (eAct.symm i).1 ≠ u := hiff_u.not.mpr hi
                        have hne_iu : i ≠ eAct ⟨u, hu⟩ := hi
                        simp [hne_u, hne_iu, I_act]
                  · rw [if_neg htp, if_neg htp]
              · rw [if_neg hc, if_neg (fun h => hc (hcond_iff.mpr h))]
            · intro e' _ hnot
              rw [if_neg]; intro hvld
              dsimp only [bValid] at hvld; rw [dif_pos hu, decide_eq_true_eq] at hvld
              apply hnot; refine Finset.mem_map.mpr ⟨⟨e'.1, by dsimp only [iu]; rw [hEu]; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro i _ hnot
          have hi_eq : i = i_e := by
            by_contra hne'; exact hnot (Finset.mem_erase.mpr ⟨hne', Finset.mem_univ _⟩)
          subst hi_eq
          refine Finset.sum_eq_zero fun E'_A _ => ?_
          rw [if_neg]; rintro ⟨hle', _⟩
          have hE0 : (E_act i_e : ℤ) = 0 := by
            have : E_act i_e = 0 := by dsimp only [E_act, i_e]; rw [Equiv.symm_apply_apply]; exact hEB_e
            exact_mod_cast this
          have hJ' : (if i_e = i_o then (seams_act.card * (L_A - 1) : ℤ)
              else if i_e ∈ seams_act then -(L_A : ℤ) else -1) = -((m_B : ℤ) + 1) := by
            rw [if_neg hio_ne.symm, if_pos hi_e_mem]; dsimp only [L_A]; push_cast; rfl
          have hval : (0 : ℤ) ≤ (E'_A.1 : ℤ) := Int.natCast_nonneg _
          linarith

/-! ### Section 3 (Part 8b): `(1 + 5 * g) * (g + 1)` Scaled Bounds & Bit-Budget Log Lemma -/

private lemma p8_sq_le_sq_nat {a b : ℕ} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hlt; push Not at hlt
  have : b ^ 2 < a ^ 2 := by nlinarith only [hlt]
  omega

private lemma p8_nat_sqrt_mul_le (K a : ℕ) : Nat.sqrt (K * a) ≤ K * Nat.sqrt a + K := by
  by_cases hK : K = 0
  · subst hK; simp
  · have h1 : Nat.sqrt (K * a) ^ 2 ≤ (K * Nat.sqrt a + K) ^ 2 := by
      have ha : a < (Nat.sqrt a + 1) ^ 2 := Nat.lt_succ_sqrt' a
      have hsq : Nat.sqrt (K * a) ^ 2 ≤ K * a := Nat.sqrt_le' _
      have hK2 : K ≤ K ^ 2 := le_self_pow₀ (by omega) (by norm_num)
      calc Nat.sqrt (K * a) ^ 2 ≤ K * a := hsq
        _ ≤ K * (Nat.sqrt a + 1) ^ 2 := Nat.mul_le_mul_left K (le_of_lt ha)
        _ ≤ K ^ 2 * (Nat.sqrt a + 1) ^ 2 := Nat.mul_le_mul_right _ hK2
        _ = (K * Nat.sqrt a + K) ^ 2 := by ring
    exact p8_sq_le_sq_nat h1

private lemma p8_nat_sqrt_add_le (a b : ℕ) : Nat.sqrt (a + b) ≤ Nat.sqrt a + Nat.sqrt b := by
  by_contra hlt; push Not at hlt
  have hge : Nat.sqrt a + Nat.sqrt b + 1 ≤ Nat.sqrt (a + b) := hlt
  have h1 : (Nat.sqrt a + Nat.sqrt b + 1) ^ 2 ≤ a + b :=
    le_trans (Nat.pow_le_pow_left hge 2) (Nat.sqrt_le' _)
  have ha : a + 1 ≤ (Nat.sqrt a + 1) ^ 2 := Nat.lt_succ_sqrt' a
  have hb : b + 1 ≤ (Nat.sqrt b + 1) ^ 2 := Nat.lt_succ_sqrt' b
  have hexp : (Nat.sqrt a + Nat.sqrt b + 1) ^ 2 + 1 =
      (Nat.sqrt a + 1) ^ 2 + (Nat.sqrt b + 1) ^ 2 + 2 * (Nat.sqrt a * Nat.sqrt b) := by ring
  omega

private lemma part8b_log_div4 (K_c x : ℕ) (hK : 1 ≤ K_c) (hx : 2 ^ (2 * K_c + 20) ≤ x) :
    K_c * (Nat.log 2 x + 1) ≤ x / 4 := by
  have hx0 : x ≠ 0 := by
    have : 1 ≤ 2 ^ (2 * K_c + 20) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hlog_ge : 2 * K_c + 20 ≤ Nat.log 2 x :=
    Nat.le_log_of_pow_le (by norm_num) hx
  have hpow_le : 2 ^ (Nat.log 2 x) ≤ x := Nat.pow_log_le_self 2 hx0
  suffices h4 : 4 * K_c * (Nat.log 2 x + 1) ≤ 2 ^ (Nat.log 2 x) by
    refine (Nat.le_div_iff_mul_le (by norm_num)).mpr ?_
    calc K_c * (Nat.log 2 x + 1) * 4 = 4 * K_c * (Nat.log 2 x + 1) := by ring
      _ ≤ 2 ^ (Nat.log 2 x) := h4
      _ ≤ x := hpow_le
  -- Induction on `n ≥ 2 * K_c + 20`: `4 * K_c * (n + 1) ≤ 2 ^ n`!
  have hind : ∀ n : ℕ, 2 * K_c + 20 ≤ n → 4 * K_c * (n + 1) ≤ 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      -- Show `4 * K_c * (2 * K_c + 21) ≤ 2 ^ (2 * K_c + 20)` by induction on `K_c ≥ 1`!
      have hbase : ∀ k : ℕ, 1 ≤ k → 4 * k * (2 * k + 21) ≤ 2 ^ (2 * k + 20) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          have hpow : 2 ^ (2 * (m + 1) + 20) = 4 * 2 ^ (2 * m + 20) := by
            have : 2 * (m + 1) + 20 = (2 * m + 20) + 2 := by ring
            rw [this, pow_add]; ring
          rw [hpow]
          have hstep : 4 * (m + 1) * (2 * (m + 1) + 21) ≤ 4 * (4 * m * (2 * m + 21)) := by
            have hm1 : 1 ≤ m := hm
            have : 4 * (4 * m * (2 * m + 21)) - 4 * (m + 1) * (2 * (m + 1) + 21) ≥ 0 := Nat.zero_le _
            nlinarith only [hm1]
          exact le_trans hstep (Nat.mul_le_mul_left 4 ih)
      exact hbase K_c hK
    | succ m hm ih =>
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
      rw [hpow]
      have hstep : 4 * K_c * (m + 1 + 1) ≤ 2 * (4 * K_c * (m + 1)) := by
        calc 4 * K_c * (m + 1 + 1) = 4 * K_c * (m + 1) + 4 * K_c := by ring
          _ ≤ 4 * K_c * (m + 1) + 4 * K_c * (m + 1) :=
              Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _
          _ = 2 * (4 * K_c * (m + 1)) := by ring
      exact le_trans hstep (Nat.mul_le_mul_left 2 ih)
  exact hind (Nat.log 2 x) hlog_ge

private lemma p8b_B_relay (g ℓ_ar D F b P M_ch R' T : ℕ)
    (hD_big : 1000 * (g + 1) ^ 2 + 1000 ≤ D)
    (hF_pos : 1 ≤ F) (hF_ge_Dpow : D ^ (1000 * (ℓ_ar + 2)) ≤ F)
    (hb_pos : 1 ≤ b) (hb_eq_FP : b = F * P)
    (hT : 2 * F ^ 3 * b * M_ch * D ^ (2 * (ℓ_ar + 1) + 25) ≤ T)
    (hRT : R' * b * F ^ 3 ≤ T) (hMch : 1 ≤ M_ch)
    (E_B : ℕ) (hEB : E_B ≤ P * ((1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * (R' * b * (F ^ 3) ^ 2))) :
    3 * Nat.sqrt (2 * R' * E_B) + 3 ≤ (T + D ^ (2 * (ℓ_ar + 1) + 25) - 1) / D ^ (2 * (ℓ_ar + 1) + 25) := by
  let c : ℕ := 2 * (ℓ_ar + 1) + 25
  let R : ℕ := R' * b
  let a_sc : ℕ := F ^ 3
  let H_en : ℕ := R * a_sc ^ 2
  let w_min : ℕ := (T + D ^ c - 1) / D ^ c
  have hD_ge2 : 2 ≤ D := by omega
  have hDc_pos : 0 < D ^ c := Nat.pow_pos (by omega)
  have hF_big : 200 * (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * D ^ (2 * c) ≤ F := by
    have hc_le : 2 * c + 10 ≤ 1000 * (ℓ_ar + 2) := by dsimp only [c]; omega
    have hcoef : 200 * (1 + 5 * g) * (g + 1) * 700000 ≤ D ^ 8 := by
      have h1 : 1 + 5 * g ≤ 6 * (g + 1) := by omega
      have h2 : (1 + 5 * g) * (g + 1) ≤ 6 * (g + 1) ^ 2 := by nlinarith only [h1]
      have h3 : 6 * (g + 1) ^ 2 ≤ D := by omega
      have h4 : 200 * 700000 ≤ D ^ 4 := by
        have : 1000 ≤ D := by omega
        calc 200 * 700000 ≤ 1000 ^ 4 := by norm_num
          _ ≤ D ^ 4 := Nat.pow_le_pow_left this 4
      calc 200 * (1 + 5 * g) * (g + 1) * 700000
          = (200 * 700000) * ((1 + 5 * g) * (g + 1)) := by ring
        _ ≤ D ^ 4 * D := Nat.mul_le_mul h4 (le_trans h2 h3)
        _ = D ^ 5 := by ring
        _ ≤ D ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    calc 200 * (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * D ^ (2 * c)
        ≤ D ^ 8 * D ^ 2 * D ^ (2 * c) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoef)
      _ = D ^ (2 * c + 10) := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ D ^ (1000 * (ℓ_ar + 2)) := Nat.pow_le_pow_right (by omega) hc_le
      _ ≤ F := hF_ge_Dpow
  have hmul : 2 * R' * E_B * (100 * (D ^ c) ^ 2) ≤ T ^ 2 := by
    have h1 : F * (2 * R' * E_B) ≤ 2 * (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * (R * a_sc) ^ 2 := by
      have hFP : F * (R' * P) = R := by dsimp only [R]; rw [hb_eq_FP]; ring
      calc F * (2 * R' * E_B)
          ≤ F * (2 * R' * (P * ((1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * H_en))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hEB)
        _ = 2 * (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * (F * (R' * P)) * H_en := by ring
        _ = 2 * (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * (R * a_sc) ^ 2 := by rw [hFP]; dsimp only [H_en]; ring
    have h2 : (100 * (D ^ c) ^ 2) * (2 * (1 + 5 * g) * (g + 1) * 700000 * D ^ 2) ≤ F := by
      have : (D ^ c) ^ 2 = D ^ (2 * c) := by rw [← pow_mul]; congr 1; ring
      rw [this]
      calc (100 * D ^ (2 * c)) * (2 * (1 + 5 * g) * (g + 1) * 700000 * D ^ 2)
          = 200 * (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * D ^ (2 * c) := by ring
        _ ≤ F := hF_big
    have h3 : F * (2 * R' * E_B * (100 * (D ^ c) ^ 2)) ≤ F * T ^ 2 := by
      calc F * (2 * R' * E_B * (100 * (D ^ c) ^ 2))
          = (100 * (D ^ c) ^ 2) * (F * (2 * R' * E_B)) := by ring
        _ ≤ (100 * (D ^ c) ^ 2) * (2 * (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * (R * a_sc) ^ 2) :=
            Nat.mul_le_mul_left _ h1
        _ = ((100 * (D ^ c) ^ 2) * (2 * (1 + 5 * g) * (g + 1) * 700000 * D ^ 2)) * (R * a_sc) ^ 2 := by ring
        _ ≤ F * (R * a_sc) ^ 2 := Nat.mul_le_mul_right _ h2
        _ ≤ F * T ^ 2 := Nat.mul_le_mul_left F (Nat.pow_le_pow_left hRT 2)
    exact Nat.le_of_mul_le_mul_left h3 hF_pos
  have hsq : Nat.sqrt (2 * R' * E_B) * (10 * D ^ c) ≤ T := by
    refine p8_sq_le_sq_nat ?_
    calc (Nat.sqrt (2 * R' * E_B) * (10 * D ^ c)) ^ 2
        = (Nat.sqrt (2 * R' * E_B)) ^ 2 * (100 * (D ^ c) ^ 2) := by ring
      _ ≤ (2 * R' * E_B) * (100 * (D ^ c) ^ 2) := Nat.mul_le_mul_right _ (Nat.sqrt_le' _)
      _ ≤ T ^ 2 := hmul
  have hdiv10 : Nat.sqrt (2 * R' * E_B) ≤ T / (10 * D ^ c) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr hsq
  have hT_ge10 : 10 * D ^ c ≤ T := by
    have ha10 : 10 ≤ a_sc := le_trans (le_trans (by omega : 10 ≤ D)
      (le_trans (le_self_pow₀ (by omega : 1 ≤ D) (by omega : 1000 * (ℓ_ar + 2) ≠ 0)) hF_ge_Dpow))
      (le_self_pow₀ hF_pos (by norm_num))
    have hbm : 1 ≤ b * M_ch := Nat.mul_pos hb_pos hMch
    have h1 : 10 * D ^ c ≤ 2 * a_sc * b * M_ch * D ^ c := by
      calc 10 * D ^ c ≤ a_sc * D ^ c := Nat.mul_le_mul_right _ ha10
        _ = a_sc * 1 * D ^ c := by ring
        _ ≤ a_sc * (2 * (b * M_ch)) * D ^ c := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        _ = 2 * a_sc * b * M_ch * D ^ c := by ring
    exact le_trans h1 hT
  have hwmin_ge : T / D ^ c ≤ w_min := Nat.div_le_div_right (by omega)
  have h10 : 10 * (T / (10 * D ^ c)) ≤ T / D ^ c := by
    rw [Nat.le_div_iff_mul_le hDc_pos]
    calc 10 * (T / (10 * D ^ c)) * D ^ c = (T / (10 * D ^ c)) * (10 * D ^ c) := by ring
      _ ≤ T := Nat.div_mul_le_self T _
  have hge10 : 10 ≤ T / D ^ c := (Nat.le_div_iff_mul_le hDc_pos).mpr hT_ge10
  dsimp only [w_min, c] at hwmin_ge h10 hge10 hdiv10
  omega

private lemma p8b_sqrt_Kg (g ℓ_ar D F R T : ℕ)
    (hD_big : 1000 * (g + 1) ^ 2 + 1000 ≤ D)
    (hF_pos : 1 ≤ F) (hF_ge_Dpow : D ^ (1000 * (ℓ_ar + 2)) ≤ F)
    (hRT : R * F ^ 3 ≤ T) (hT1 : 1 ≤ T) :
    let c : ℕ := 2 * (ℓ_ar + 1) + 25
    3 * Nat.sqrt (2 * R * (3 * (g + 1))) ≤ (T + D ^ c - 1) / D ^ c := by
  intro c
  let K_g : ℕ := 3 * (g + 1)
  have hD1 : 1 ≤ D := by omega
  have hDc_pos : 0 < D ^ c := Nat.pow_pos hD1
  have hg_sq : g + 1 ≤ (g + 1) ^ 2 := le_self_pow₀ (by omega) (by norm_num)
  have h200 : 200 * K_g ≤ D := by dsimp only [K_g]; omega
  have h1 : 2 * R * K_g * (100 * (D ^ c) ^ 2) ≤ T ^ 2 := by
    have h2 : 2 * K_g * (100 * (D ^ c) ^ 2) ≤ F ^ 3 := by
      have hDc2 : (D ^ c) ^ 2 = D ^ (2 * c) := by rw [← pow_mul]; congr 1; ring
      rw [hDc2]
      have hcoef : 200 * K_g ≤ D ^ 3 := le_trans h200 (le_self_pow₀ hD1 (by norm_num))
      calc 2 * K_g * (100 * D ^ (2 * c)) = (200 * K_g) * D ^ (2 * c) := by ring
        _ ≤ D ^ 3 * D ^ (2 * c) := Nat.mul_le_mul_right _ hcoef
        _ = D ^ (2 * c + 3) := by rw [← pow_add]; congr 1; omega
        _ ≤ D ^ (1000 * (ℓ_ar + 2)) := Nat.pow_le_pow_right hD1 (by dsimp only [c]; omega)
        _ ≤ F := hF_ge_Dpow
        _ ≤ F ^ 3 := le_self_pow₀ hF_pos (by norm_num)
    calc 2 * R * K_g * (100 * (D ^ c) ^ 2)
        = R * (2 * K_g * (100 * (D ^ c) ^ 2)) := by ring
      _ ≤ R * F ^ 3 := Nat.mul_le_mul_left R h2
      _ ≤ T := hRT
      _ ≤ T ^ 2 := le_self_pow₀ hT1 (by norm_num)
  have h2 : Nat.sqrt (2 * R * K_g) * (10 * D ^ c) ≤ T := by
    refine p8_sq_le_sq_nat ?_
    calc (Nat.sqrt (2 * R * K_g) * (10 * D ^ c)) ^ 2
        = (Nat.sqrt (2 * R * K_g)) ^ 2 * (100 * (D ^ c) ^ 2) := by ring
      _ ≤ (2 * R * K_g) * (100 * (D ^ c) ^ 2) := Nat.mul_le_mul_right _ (Nat.sqrt_le' _)
      _ ≤ T ^ 2 := h1
  have hdiv : Nat.sqrt (2 * R * K_g) ≤ T / (10 * D ^ c) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr h2
  have h10 : 10 * (T / (10 * D ^ c)) ≤ T / D ^ c := by
    rw [Nat.le_div_iff_mul_le hDc_pos]
    calc 10 * (T / (10 * D ^ c)) * D ^ c = (T / (10 * D ^ c)) * (10 * D ^ c) := by ring
      _ ≤ T := Nat.div_mul_le_self T _
  have hw_ge : T / D ^ c ≤ (T + D ^ c - 1) / D ^ c := Nat.div_le_div_right (by omega)
  dsimp only [K_g] at hdiv
  omega

private lemma p8b_frz_bounds (g D C_7 M_ch U K_exp R H_en T W w_min E_cell_cap : ℕ)
    (hg : 1 ≤ g) (hD_Kg : 2 * (3 * (g + 1)) + 10 ≤ D)
    (hMch : 1 ≤ M_ch) (hU1 : 1 ≤ U) (hwmin_pos : 1 ≤ w_min)
    (hKexp : K_exp = 1300000 * g * D ^ 2 + 1)
    (hEcap_le : E_cell_cap ≤ (3 * (g + 1)) * ((2 * g + 2) * 700000 * D ^ 2 * H_en))
    (hsqrt_Kg : 3 * Nat.sqrt (2 * R * (3 * (g + 1))) ≤ w_min)
    (hFrz7 : ∀ (nFrz : ℕ) (E_frz ext_frz w_frz : Fin nFrz → ℕ),
      nFrz ≤ 2 * (W / (D * T)) →
      (∀ a, E_frz a ≤ (2 * g + 2) * 700000 * D ^ 2 * H_en) →
      T * (∑ a : Fin nFrz, E_frz a) ≤ (1 + 5 * g) * 200 * W * H_en →
      (∀ a, ext_frz a ≤ 100 * D * T) →
      (∑ a : Fin nFrz, (ext_frz a) ^ 2) ≤ W * T →
      (∀ a, w_frz a ≤ ext_frz a + 3 * Nat.sqrt (2 * R * E_frz a) + M_ch * (2 * K_exp * U + 4) * w_min) →
      nFrz ≤ C_7 * W / (D * T) ∧ (∀ a, w_frz a ≤ C_7 * D * T) ∧
      (∑ a : Fin nFrz, (w_frz a) ^ 2) ≤ C_7 * W * T ∧
      (∑ a : Fin nFrz, (w_frz a : ℝ)) ≤ (C_7 : ℝ) * (W : ℝ) / Real.sqrt (D : ℝ))
    (nFrz : ℕ) (E_frz ext_frz w_frz : Fin nFrz → ℕ)
    (hnFrz : nFrz ≤ 2 * (W / (D * T))) (hEfrz : ∀ a, E_frz a ≤ E_cell_cap)
    (hSumE : T * (∑ a : Fin nFrz, E_frz a) ≤ (1 + 5 * g) * 200 * W * H_en)
    (hext : ∀ a, ext_frz a ≤ 100 * D * T) (hSumExt : (∑ a : Fin nFrz, (ext_frz a) ^ 2) ≤ W * T)
    (hw : ∀ a, w_frz a ≤ ext_frz a + 3 * Nat.sqrt (2 * R * E_frz a) + M_ch * (2 * K_exp * U + 4) * w_min) :
    let C : ℕ := (3 * (g + 1) + 1) ^ 2 * C_7
    nFrz ≤ C * W / (D * T) ∧
    (∀ a, w_frz a ≤ C * D * T) ∧
    (∑ a : Fin nFrz, (w_frz a) ^ 2) ≤ C * W * T ∧
    (∑ a : Fin nFrz, (w_frz a : ℝ)) ≤ (C : ℝ) * (W : ℝ) / Real.sqrt (D : ℝ) := by
  intro C
  let K_g : ℕ := 3 * (g + 1)
  have hKg_pos : 1 ≤ K_g := by dsimp only [K_g]; omega
  let E_sc : Fin nFrz → ℕ := fun a => E_frz a / K_g
  let w_sc : Fin nFrz → ℕ := fun a =>
    ext_frz a + 3 * Nat.sqrt (2 * R * E_sc a) + M_ch * (2 * K_exp * U + 4) * w_min
  have hEsc_cap : ∀ a, E_sc a ≤ (2 * g + 2) * 700000 * D ^ 2 * H_en := fun a =>
    Nat.div_le_of_le_mul (le_trans (hEfrz a) hEcap_le)
  have hEsc_sum : T * (∑ a : Fin nFrz, E_sc a) ≤ (1 + 5 * g) * 200 * W * H_en :=
    le_trans (Nat.mul_le_mul_left T (Finset.sum_le_sum fun a _ => Nat.div_le_self _ _)) hSumE
  obtain ⟨hn7, hmax7, hsq7, hL1_7⟩ := hFrz7 nFrz E_sc ext_frz w_sc hnFrz hEsc_cap hEsc_sum
    hext hSumExt (fun _ => le_refl _)
  have hw_le_sc : ∀ a : Fin nFrz, w_frz a ≤ (K_g + 1) * w_sc a := by
    intro a
    have hE_div : E_frz a ≤ K_g * E_sc a + K_g := by
      have := Nat.div_add_mod (E_frz a) K_g; have := Nat.mod_lt (E_frz a) hKg_pos; dsimp only [E_sc]; omega
    have hsq_add : Nat.sqrt (2 * R * E_frz a) ≤
        K_g * Nat.sqrt (2 * R * E_sc a) + K_g + Nat.sqrt (2 * R * K_g) := by
      have h1 : 2 * R * E_frz a ≤ K_g * (2 * R * E_sc a) + 2 * R * K_g := by
        calc 2 * R * E_frz a ≤ 2 * R * (K_g * E_sc a + K_g) := Nat.mul_le_mul_left _ hE_div
          _ = K_g * (2 * R * E_sc a) + 2 * R * K_g := by ring
      have h2 := p8_nat_sqrt_add_le (K_g * (2 * R * E_sc a)) (2 * R * K_g)
      have h3 := p8_nat_sqrt_mul_le K_g (2 * R * E_sc a)
      exact le_trans (Nat.sqrt_le_sqrt h1) (le_trans h2 (by omega))
    have hpad_ge : 3 * K_g + w_min ≤ M_ch * (2 * K_exp * U + 4) * w_min := by
      have h2 : 3 * K_g + 1 ≤ 2 * K_exp * U + 4 := by
        have hKg_D2 : K_g ≤ D ^ 2 := le_trans (by omega : K_g ≤ D) (le_self_pow₀ (by omega) (by norm_num))
        have hK_ge : 3 * K_g ≤ 2 * K_exp := by
          rw [hKexp]
          have h1 : 3 * D ^ 2 ≤ 2 * (1300000 * g * D ^ 2) := by
            have h3 : 3 ≤ 2 * 1300000 * g := by omega
            calc 3 * D ^ 2 ≤ (2 * 1300000 * g) * D ^ 2 := Nat.mul_le_mul_right _ h3
              _ = 2 * (1300000 * g * D ^ 2) := by ring
          omega
        have hU : 2 * K_exp ≤ 2 * K_exp * U := Nat.le_mul_of_pos_right _ hU1
        omega
      calc 3 * K_g + w_min = 3 * K_g + 1 * w_min := by ring
        _ ≤ 3 * K_g * w_min + 1 * w_min := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hwmin_pos) _
        _ = (3 * K_g + 1) * w_min := by ring
        _ ≤ (2 * K_exp * U + 4) * w_min := Nat.mul_le_mul_right w_min h2
        _ ≤ M_ch * ((2 * K_exp * U + 4) * w_min) := Nat.le_mul_of_pos_left _ hMch
        _ = M_ch * (2 * K_exp * U + 4) * w_min := by ring
    have hwa := hw a
    have hext_le : ext_frz a ≤ K_g * ext_frz a := Nat.le_mul_of_pos_left _ hKg_pos
    have h3s : 3 * (K_g * Nat.sqrt (2 * R * E_sc a)) = K_g * (3 * Nat.sqrt (2 * R * E_sc a)) := by ring
    have hstep1 : w_frz a ≤ K_g * ext_frz a + K_g * (3 * Nat.sqrt (2 * R * E_sc a)) +
        (3 * K_g + w_min) + M_ch * (2 * K_exp * U + 4) * w_min := by
      have := Nat.mul_le_mul_left 3 hsq_add
      linarith
    have hstep2 : w_frz a ≤ K_g * (ext_frz a + 3 * Nat.sqrt (2 * R * E_sc a)) +
        2 * (M_ch * (2 * K_exp * U + 4) * w_min) := by linarith
    have h2le : 2 * (M_ch * (2 * K_exp * U + 4) * w_min) ≤
        (K_g + 1) * (M_ch * (2 * K_exp * U + 4) * w_min) := Nat.mul_le_mul_right _ (by omega)
    have hKle : K_g * (ext_frz a + 3 * Nat.sqrt (2 * R * E_sc a)) ≤
        (K_g + 1) * (ext_frz a + 3 * Nat.sqrt (2 * R * E_sc a)) := Nat.mul_le_mul_right _ (by omega)
    dsimp only [w_sc]; linarith
  have hC7_le_C : C_7 ≤ C := Nat.le_mul_of_pos_left C_7 (Nat.pow_pos (by omega))
  refine ⟨le_trans hn7 (Nat.div_le_div_right (Nat.mul_le_mul_right W hC7_le_C)), ?_, ?_, ?_⟩
  · intro a
    calc w_frz a ≤ (K_g + 1) * w_sc a := hw_le_sc a
      _ ≤ (K_g + 1) * (C_7 * D * T) := Nat.mul_le_mul_left _ (hmax7 a)
      _ ≤ (K_g + 1) ^ 2 * (C_7 * D * T) := Nat.mul_le_mul_right _ (le_self_pow₀ (by omega) (by norm_num))
      _ = C * D * T := by dsimp only [C, K_g]; ring
  · calc (∑ a : Fin nFrz, (w_frz a) ^ 2)
        ≤ ∑ a : Fin nFrz, ((K_g + 1) * w_sc a) ^ 2 :=
          Finset.sum_le_sum fun a _ => Nat.pow_le_pow_left (hw_le_sc a) 2
      _ = (K_g + 1) ^ 2 * ∑ a : Fin nFrz, (w_sc a) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      _ ≤ (K_g + 1) ^ 2 * (C_7 * W * T) := Nat.mul_le_mul_left _ hsq7
      _ = C * W * T := by dsimp only [C, K_g]; ring
  · have hreal : (∑ a : Fin nFrz, (w_frz a : ℝ)) ≤ ((K_g + 1 : ℕ) : ℝ) * (∑ a : Fin nFrz, (w_sc a : ℝ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun a _ => by exact_mod_cast hw_le_sc a
    have hK_le : ((K_g + 1 : ℕ) : ℝ) ≤ ((K_g + 1) ^ 2 : ℕ) := by
      exact_mod_cast le_self_pow₀ (by omega : 1 ≤ K_g + 1) (by norm_num)
    calc (∑ a : Fin nFrz, (w_frz a : ℝ))
        ≤ ((K_g + 1 : ℕ) : ℝ) * (∑ a : Fin nFrz, (w_sc a : ℝ)) := hreal
      _ ≤ ((K_g + 1 : ℕ) : ℝ) * ((C_7 : ℝ) * (W : ℝ) / Real.sqrt (D : ℝ)) :=
          mul_le_mul_of_nonneg_left hL1_7 (Nat.cast_nonneg _)
      _ ≤ (((K_g + 1) ^ 2 : ℕ) : ℝ) * ((C_7 : ℝ) * (W : ℝ) / Real.sqrt (D : ℝ)) :=
          mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = (C : ℝ) * (W : ℝ) / Real.sqrt (D : ℝ) := by dsimp only [C, K_g]; push_cast; ring

private lemma p8b_act_max (g ℓ_ar D U K_exp R_blk b H_en T w_min E_cell_cap : ℕ)
    (hD_Kg : 2 * (3 * (g + 1) + 2) ≤ D) (hU1 : 1 ≤ U)
    (hEcap_le : E_cell_cap ≤ (3 * (g + 1)) * ((2 * g + 2) * 700000 * D ^ 2 * H_en))
    (hsqrt_K : 3 * Nat.sqrt (2 * (R_blk * b) * (3 * (g + 1))) ≤ w_min)
    (hAct7 : ∀ E_sc : ℕ, E_sc ≤ (2 * g + 2) * 700000 * D ^ 2 * H_en →
      2 * ((3 * Nat.sqrt (2 * (R_blk * b) * E_sc) + 3) +
        K_exp * (3 * Nat.sqrt (2 * (R_blk * b) * E_sc) + 3) +
        g * (3 * Nat.sqrt (2 * (R_blk * b) * (650000 * D ^ 2 * H_en)) + 3) +
        (2 * K_exp * U + 4) * w_min) + 3 * w_min ≤ T / D ^ (ℓ_ar + 1))
    (E_cell : ℕ) (hEc : E_cell ≤ E_cell_cap) :
    2 * ((3 * Nat.sqrt (2 * (R_blk * b) * E_cell) + 3) +
      K_exp * (3 * Nat.sqrt (2 * (R_blk * b) * E_cell) + 3) +
      g * (3 * Nat.sqrt (2 * (R_blk * b) * (650000 * D ^ 2 * H_en)) + 3) +
      (4 * K_exp * U + 4) * w_min) + 3 * w_min ≤ T / D ^ ℓ_ar := by
  let K_g : ℕ := 3 * (g + 1)
  have hKg_pos : 1 ≤ K_g := by dsimp only [K_g]; omega
  let E_sc : ℕ := E_cell / K_g
  have hEsc : E_sc ≤ (2 * g + 2) * 700000 * D ^ 2 * H_en :=
    Nat.div_le_of_le_mul (le_trans hEc hEcap_le)
  have h7 := hAct7 E_sc hEsc
  have hE_div : E_cell ≤ K_g * E_sc + K_g := by
    have := Nat.div_add_mod E_cell K_g; have := Nat.mod_lt E_cell hKg_pos; dsimp only [E_sc]; omega
  have hsqrt_le : 3 * Nat.sqrt (2 * (R_blk * b) * E_cell) + 3 ≤
      (K_g + 1) * (3 * Nat.sqrt (2 * (R_blk * b) * E_sc) + 3) + w_min := by
    have h1 : 2 * (R_blk * b) * E_cell ≤ K_g * (2 * (R_blk * b) * E_sc) + 2 * (R_blk * b) * K_g := by
      calc 2 * (R_blk * b) * E_cell ≤ 2 * (R_blk * b) * (K_g * E_sc + K_g) := Nat.mul_le_mul_left _ hE_div
        _ = K_g * (2 * (R_blk * b) * E_sc) + 2 * (R_blk * b) * K_g := by ring
    have h2 := p8_nat_sqrt_add_le (K_g * (2 * (R_blk * b) * E_sc)) (2 * (R_blk * b) * K_g)
    have h3 := p8_nat_sqrt_mul_le K_g (2 * (R_blk * b) * E_sc)
    have h4 : Nat.sqrt (2 * (R_blk * b) * E_cell) ≤
        K_g * Nat.sqrt (2 * (R_blk * b) * E_sc) + K_g + Nat.sqrt (2 * (R_blk * b) * K_g) :=
      le_trans (Nat.sqrt_le_sqrt h1) (le_trans h2 (by omega))
    have h5 := Nat.mul_le_mul_left 3 h4
    have hK_mul : 3 * (K_g * Nat.sqrt (2 * (R_blk * b) * E_sc)) =
        K_g * (3 * Nat.sqrt (2 * (R_blk * b) * E_sc)) := by ring
    have hexp : (K_g + 1) * (3 * Nat.sqrt (2 * (R_blk * b) * E_sc) + 3) =
        K_g * (3 * Nat.sqrt (2 * (R_blk * b) * E_sc)) + 3 * K_g +
          3 * Nat.sqrt (2 * (R_blk * b) * E_sc) + 3 := by ring
    linarith
  have h1_le : 1 + K_exp ≤ 2 * K_exp * U + 4 := by
    have hKU : K_exp ≤ K_exp * U := Nat.le_mul_of_pos_right _ hU1
    have h2KU : K_exp * U ≤ 2 * (K_exp * U) := by omega
    have heq : 2 * K_exp * U = 2 * (K_exp * U) := by ring
    omega
  set A_c := (1 + K_exp) * (3 * Nat.sqrt (2 * (R_blk * b) * E_cell) + 3)
  set A_s := (1 + K_exp) * (3 * Nat.sqrt (2 * (R_blk * b) * E_sc) + 3)
  set G_term := g * (3 * Nat.sqrt (2 * (R_blk * b) * (650000 * D ^ 2 * H_en)) + 3)
  set W_term := (2 * K_exp * U + 4) * w_min
  have hW4 : (4 * K_exp * U + 4) * w_min ≤ 2 * W_term := by
    have h4 : 4 * K_exp * U = 2 * (2 * K_exp * U) := by ring
    have : 4 * K_exp * U + 4 ≤ 2 * (2 * K_exp * U + 4) := by omega
    calc (4 * K_exp * U + 4) * w_min ≤ (2 * (2 * K_exp * U + 4)) * w_min := Nat.mul_le_mul_right w_min this
      _ = 2 * W_term := by dsimp only [W_term]; ring
  have hA : A_c ≤ (K_g + 1) * A_s + W_term := by
    calc A_c ≤ (1 + K_exp) * ((K_g + 1) * (3 * Nat.sqrt (2 * (R_blk * b) * E_sc) + 3) + w_min) :=
          Nat.mul_le_mul_left _ hsqrt_le
      _ = (K_g + 1) * A_s + (1 + K_exp) * w_min := by dsimp only [A_s]; ring
      _ ≤ (K_g + 1) * A_s + W_term := Nat.add_le_add_left (Nat.mul_le_mul_right w_min h1_le) _
  have hLHS_le : 2 * (A_c + G_term + (4 * K_exp * U + 4) * w_min) + 3 * w_min ≤
      (2 * (K_g + 2)) * (2 * (A_s + G_term + W_term) + 3 * w_min) := by
    have h1 : (K_g + 1) * A_s ≤ (2 * (K_g + 2)) * A_s := Nat.mul_le_mul_right A_s (by omega)
    have h2 : G_term ≤ (2 * (K_g + 2)) * G_term := Nat.le_mul_of_pos_left G_term (by omega)
    have h3 : 3 * W_term ≤ (2 * (K_g + 2)) * W_term := Nat.mul_le_mul_right W_term (by omega)
    have h4 : 3 * w_min ≤ (2 * (K_g + 2)) * (3 * w_min) := Nat.le_mul_of_pos_left (3 * w_min) (by omega)
    linarith
  have hLHS_eq : 2 * ((3 * Nat.sqrt (2 * (R_blk * b) * E_cell) + 3) +
      K_exp * (3 * Nat.sqrt (2 * (R_blk * b) * E_cell) + 3) + G_term + (4 * K_exp * U + 4) * w_min) + 3 * w_min =
      2 * (A_c + G_term + (4 * K_exp * U + 4) * w_min) + 3 * w_min := by dsimp only [A_c]; ring
  have h7' : 2 * (A_s + G_term + W_term) + 3 * w_min ≤ T / D ^ (ℓ_ar + 1) := by
    have heq : 2 * (A_s + G_term + W_term) + 3 * w_min =
        2 * ((3 * Nat.sqrt (2 * (R_blk * b) * E_sc) + 3) +
          K_exp * (3 * Nat.sqrt (2 * (R_blk * b) * E_sc) + 3) + G_term + W_term) + 3 * w_min := by
      dsimp only [A_s]; ring
    rw [heq]; exact h7
  have hdiv_step : (2 * (K_g + 2)) * (T / D ^ (ℓ_ar + 1)) ≤ T / D ^ ℓ_ar := by
    have hDl_pos : 0 < D ^ ℓ_ar := Nat.pow_pos (by omega)
    rw [Nat.le_div_iff_mul_le hDl_pos]
    calc (2 * (K_g + 2)) * (T / D ^ (ℓ_ar + 1)) * D ^ ℓ_ar
        ≤ D * (T / D ^ (ℓ_ar + 1)) * D ^ ℓ_ar :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [K_g]; omega))
      _ = (T / D ^ (ℓ_ar + 1)) * (D ^ ℓ_ar * D) := by ring
      _ = (T / D ^ (ℓ_ar + 1)) * D ^ (ℓ_ar + 1) := by rw [pow_succ]
      _ ≤ T := Nat.div_mul_le_self T _
  rw [hLHS_eq]
  exact le_trans hLHS_le (le_trans (Nat.mul_le_mul_left _ h7') hdiv_step)

private lemma p8b_glob_act (g D C_7 M_ch U K_exp T W w_min sumFrzAr sumSeamR : ℕ)
    (hGlob7 : ∀ (s1 s2 : ℕ), s1 ≤ C_7 * W → s2 ≤ 11 * W →
      (2 * Nat.log 2 (1 + K_exp + g + 2 * K_exp * U + 2) + 3) *
        (s1 + 12 * s2 + 3 * g * (W / (D * T)) * M_ch) +
      (W / (D * T)) * M_ch * 6 * (1 + K_exp + g + 2 * K_exp * U + 2) * w_min +
      (650000 * g * D * (W / T)) * U * M_ch * 4 * w_min ≤
        C_7 * W * (1 + Nat.log 2 D) ^ 2)
    (hFrzAr : sumFrzAr ≤ (3 * (g + 1) + 1) ^ 2 * C_7 * W) (hSeamR : sumSeamR ≤ 11 * W) :
    (2 * Nat.log 2 (1 + K_exp + g + 2 * K_exp * U + 2) + 3) *
      (sumFrzAr + 24 * sumSeamR + 6 * g * (W / (D * T)) * M_ch) +
    (W / (D * T)) * M_ch * 6 * (1 + K_exp + g + 2 * K_exp * U + 2) * w_min +
    (650000 * g * D * (W / T)) * U * M_ch * 4 * w_min ≤
      (3 * (g + 1) + 1) ^ 2 * C_7 * W * (1 + Nat.log 2 D) ^ 2 := by
  let K2 : ℕ := (3 * (g + 1) + 1) ^ 2
  have hK2_ge2 : 2 ≤ K2 := by
    have h4 : 4 ≤ 3 * (g + 1) + 1 := by omega
    calc 2 ≤ 4 ^ 2 := by norm_num
      _ ≤ K2 := Nat.pow_le_pow_left h4 2
  have h7' := hGlob7 (C_7 * W) sumSeamR (le_refl _) hSeamR
  have h1 : sumFrzAr ≤ K2 * (C_7 * W) := by
    calc sumFrzAr ≤ K2 * C_7 * W := hFrzAr
      _ = K2 * (C_7 * W) := by ring
  set L_log := 2 * Nat.log 2 (1 + K_exp + g + 2 * K_exp * U + 2) + 3
  set R_rest := 12 * sumSeamR + 3 * g * (W / (D * T)) * M_ch
  set T2 := (W / (D * T)) * M_ch * 6 * (1 + K_exp + g + 2 * K_exp * U + 2) * w_min
  set T3 := (650000 * g * D * (W / T)) * U * M_ch * 4 * w_min
  have hinner : sumFrzAr + 2 * R_rest ≤ K2 * (C_7 * W + R_rest) := by
    have h2 : 2 * R_rest ≤ K2 * R_rest := Nat.mul_le_mul_right R_rest hK2_ge2
    linarith
  have hterm1 : L_log * (sumFrzAr + 2 * R_rest) ≤ K2 * (L_log * (C_7 * W + R_rest)) := by
    calc L_log * (sumFrzAr + 2 * R_rest) ≤ L_log * (K2 * (C_7 * W + R_rest)) := Nat.mul_le_mul_left L_log hinner
      _ = K2 * (L_log * (C_7 * W + R_rest)) := by ring
  have hterm2 : T2 ≤ K2 * T2 := Nat.le_mul_of_pos_left T2 (by omega)
  have hterm3 : T3 ≤ K2 * T3 := Nat.le_mul_of_pos_left T3 (by omega)
  have hK_mul : L_log * (sumFrzAr + 2 * R_rest) + T2 + T3 ≤ K2 * (L_log * (C_7 * W + R_rest) + T2 + T3) := by
    linarith
  have h7'' : L_log * (C_7 * W + R_rest) + T2 + T3 ≤ C_7 * W * (1 + Nat.log 2 D) ^ 2 := by
    have : C_7 * W + 12 * sumSeamR + 3 * g * (W / (D * T)) * M_ch = C_7 * W + R_rest := by
      dsimp only [R_rest]; ring
    rw [← this]; exact h7'
  have hassoc : sumFrzAr + 24 * sumSeamR + 6 * g * (W / (D * T)) * M_ch = sumFrzAr + 2 * R_rest := by
    dsimp only [R_rest]; ring
  rw [hassoc]
  calc L_log * (sumFrzAr + 2 * R_rest) + T2 + T3
      ≤ K2 * (L_log * (C_7 * W + R_rest) + T2 + T3) := hK_mul
    _ ≤ K2 * (C_7 * W * (1 + Nat.log 2 D) ^ 2) := Nat.mul_le_mul_left K2 h7''
    _ = K2 * C_7 * W * (1 + Nat.log 2 D) ^ 2 := by ring

private lemma p8b_log_Khub_le_U (g D : ℕ) (hg : 1 ≤ g)
    (hD_big : 1000 * (g + 1) ^ 2 + 1000 ≤ D) :
    let U : ℕ := D ^ 4
    let K_exp : ℕ := 1300000 * g * D ^ 2 + 1
    2 * Nat.log 2 (1 + K_exp + g + 2 * K_exp * U + 2) + 3 ≤ U := by
  intro U K_exp
  have hD5000 : 5000 ≤ D := by
    have h4 : 4 ≤ (g + 1) ^ 2 := by nlinarith only [hg]
    omega
  have hg_le_D : g ≤ D := by
    have : g + 1 ≤ (g + 1) ^ 2 := le_self_pow₀ (by omega) (by norm_num)
    omega
  have h13 : 1300000 ≤ D ^ 2 := by
    calc 1300000 ≤ 5000 ^ 2 := by norm_num
      _ ≤ D ^ 2 := Nat.pow_le_pow_left hD5000 2
  have hKexp_le : K_exp ≤ D ^ 5 + 1 := by
    dsimp only [K_exp]
    have h1 : 1300000 * g * D ^ 2 ≤ D ^ 2 * D * D ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul h13 hg_le_D)
    have h2 : D ^ 2 * D * D ^ 2 = D ^ 5 := by ring
    omega
  have hKhub_le : 1 + K_exp + g + 2 * K_exp * U + 2 ≤ D ^ 10 := by
    have h1 : 2 * K_exp * U ≤ 2 * (D ^ 5 + 1) * D ^ 4 :=
      Nat.mul_le_mul_right U (Nat.mul_le_mul_left 2 hKexp_le)
    have hD1 : 1 ≤ D := by omega
    have hD5 : D ^ 5 ≤ D ^ 9 := Nat.pow_le_pow_right hD1 (by omega)
    have hD4 : D ^ 4 ≤ D ^ 9 := Nat.pow_le_pow_right hD1 (by omega)
    have hD9 : D ≤ D ^ 9 := le_self_pow₀ hD1 (by norm_num)
    have h1_9 : 1 ≤ D ^ 9 := Nat.one_le_pow _ _ hD1
    have hD10 : 10 * D ^ 9 ≤ D ^ 10 := by
      calc 10 * D ^ 9 ≤ D * D ^ 9 := Nat.mul_le_mul_right _ (by omega)
        _ = D ^ 10 := by ring
    have hexp : 2 * (D ^ 5 + 1) * D ^ 4 = 2 * D ^ 9 + 2 * D ^ 4 := by ring
    omega
  have hD_lt_pow : D < 2 ^ (Nat.log 2 D + 1) := Nat.lt_pow_succ_log_self (by norm_num) D
  have hlog_le : Nat.log 2 (1 + K_exp + g + 2 * K_exp * U + 2) ≤ 10 * (Nat.log 2 D + 1) := by
    have hpow_gt : 1 + K_exp + g + 2 * K_exp * U + 2 < 2 ^ (10 * (Nat.log 2 D + 1)) := by
      calc 1 + K_exp + g + 2 * K_exp * U + 2 ≤ D ^ 10 := hKhub_le
        _ < (2 ^ (Nat.log 2 D + 1)) ^ 10 := Nat.pow_lt_pow_left hD_lt_pow (by norm_num)
        _ = 2 ^ (10 * (Nat.log 2 D + 1)) := by rw [← pow_mul, mul_comm]
    exact Nat.le_of_lt (Nat.log_lt_of_lt_pow (by omega) hpow_gt)
  have hlogD_le : Nat.log 2 D ≤ D := le_trans (le_of_lt (Nat.lt_two_pow_self)) (Nat.pow_log_le_self 2 (by omega))
  have hU_ge : 20 * D + 23 ≤ U := by
    have hD2 : 25 * D ≤ D ^ 2 := by
      calc 25 * D ≤ D * D := Nat.mul_le_mul_right D (by omega)
        _ = D ^ 2 := by ring
    have hD4 : D ^ 2 ≤ U := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  omega

private lemma part8b_strictPartPow_card (r₀ E : ℕ) :
    Fintype.card (StrictPartPow (2 * r₀) E) ≤ 2 ^ (3 * Nat.sqrt (2 * r₀ * E) + 3) := by
  change strictPartPowDim (2 * r₀) E ≤ 2 ^ (3 * Nat.sqrt (2 * r₀ * E) + 3)
  by_cases h0 : strictPartPowDim (2 * r₀) E = 0
  · rw [h0]; exact Nat.zero_le _
  · have hpos : (0 : ℝ) < (strictPartPowDim (2 * r₀) E : ℝ) := by positivity
    have h2pos : (0 : ℝ) < ((2 ^ (3 * Nat.sqrt (2 * r₀ * E) + 3) : ℕ) : ℝ) := by positivity
    have hlog := lambda_dim_growth.2.1 (2 * r₀) E
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hlog2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hsq3 : (1.7 : ℝ) < Real.sqrt 3 := by
      have h1 : (1.7 : ℝ) ^ 2 < 3 := by norm_num
      calc (1.7 : ℝ) = Real.sqrt ((1.7 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt 3 := Real.sqrt_lt_sqrt (by positivity) h1
    have hlam : lambdaConst ≤ 3 * Real.log 2 := by
      dsimp only [lambdaConst]
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hpi, hlog2, hsq3]
    have hrt : Real.sqrt ((2 * r₀ : ℕ) * ((E : ℝ) / 2)) ≤ (Nat.sqrt (2 * r₀ * E) : ℝ) + 1 := by
      have harg : ((2 * r₀ : ℕ) : ℝ) * ((E : ℝ) / 2) ≤ ((Nat.sqrt (2 * r₀ * E) : ℝ) + 1) ^ 2 := by
        have hlt : 2 * r₀ * E < (Nat.sqrt (2 * r₀ * E) + 1) ^ 2 := Nat.lt_succ_sqrt' _
        have hltR : ((2 * r₀ * E : ℕ) : ℝ) ≤ (((Nat.sqrt (2 * r₀ * E) + 1) ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast le_of_lt hlt
        push_cast at hltR ⊢
        have hnn : (0 : ℝ) ≤ (r₀ : ℝ) * (E : ℝ) := by positivity
        linarith
      calc Real.sqrt (((2 * r₀ : ℕ) : ℝ) * ((E : ℝ) / 2))
          ≤ Real.sqrt (((Nat.sqrt (2 * r₀ * E) : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt harg
        _ = (Nat.sqrt (2 * r₀ * E) : ℝ) + 1 := Real.sqrt_sq (by positivity)
    have hlog_le : Real.log (strictPartPowDim (2 * r₀) E : ℝ) ≤
        Real.log ((2 ^ (3 * Nat.sqrt (2 * r₀ * E) + 3) : ℕ) : ℝ) := by
      calc Real.log (strictPartPowDim (2 * r₀) E : ℝ)
          ≤ lambdaConst * Real.sqrt ((2 * r₀ : ℕ) * ((E : ℝ) / 2)) := hlog
        _ ≤ (3 * Real.log 2) * ((Nat.sqrt (2 * r₀ * E) : ℝ) + 1) :=
            mul_le_mul hlam hrt (Real.sqrt_nonneg _) (by linarith)
        _ = ((3 * Nat.sqrt (2 * r₀ * E) + 3 : ℕ) : ℝ) * Real.log 2 := by push_cast; ring
        _ = Real.log ((2 : ℝ) ^ (3 * Nat.sqrt (2 * r₀ * E) + 3)) := by rw [Real.log_pow]
        _ = Real.log ((2 ^ (3 * Nat.sqrt (2 * r₀ * E) + 3) : ℕ) : ℝ) := by push_cast; rfl
    have hR : (strictPartPowDim (2 * r₀) E : ℝ) ≤ ((2 ^ (3 * Nat.sqrt (2 * r₀ * E) + 3) : ℕ) : ℝ) :=
      (Real.log_le_log_iff hpos h2pos).mp hlog_le
    exact_mod_cast hR

private lemma part8b_scaled_bounds (p : ℕ) [Fact (Nat.Prime p)] (g ℓ_ar : ℕ)
    (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ_ar) :
    let c : ℕ := 2 * (ℓ_ar + 1) + 25
    ∃ (D₀ C : ℕ), 1 ≤ D₀ ∧ 1 ≤ C ∧
      ∀ (D : ℕ), D₀ ≤ D →
        let M_ch : ℕ := D ^ (2 * (ℓ_ar + 1) + 10)
        let U : ℕ := D ^ 4
        let s_cell : ℕ := 1 + 100 * D + g
        let K_exp : ℕ := 1300000 * g * D ^ 2 + 1
        ∃ (e_F : ℕ),
          let F : ℕ := p ^ e_F
          let a_sc : ℕ := F ^ 3
          let M_gen : ℕ := 400000 * D ^ 2 * a_sc ^ 2
          let ν : ℕ := s_cell * M_gen
          1 ≤ e_F ∧
          max (D ^ (1000 * (ℓ_ar + 2))) (10000 * (g + 1) * D) ≤ F ∧
          1 < ν ∧
          ∀ (b₀ : ℕ), 1 ≤ b₀ →
            ∃ (e_b : ℕ),
              let b : ℕ := p ^ e_b
              let e_P : ℕ := e_b - e_F
              let P : ℕ := p ^ e_P
              let M_B_max : ℕ := Nat.floor (2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2)
              let T₀ : ℕ := 2 * a_sc * b * M_ch * D ^ c
              e_F < e_b ∧ b₀ ≤ b ∧ b = F * P ∧ ν ≤ P ∧ 2 ≤ T₀ ∧
              (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1)) * D ^ c ≤ b ∧
              ∀ (T W : ℕ), T₀ ≤ T → 1 ≤ W →
                let R_blk : ℕ := T / (a_sc * b * M_ch)
                let R' : ℕ := R_blk * M_ch
                let R : ℕ := R' * b
                let H_en : ℕ := R * a_sc ^ 2
                let w_min : ℕ := (T + D ^ c - 1) / D ^ c
                let E_B_tot_cap : ℕ :=
                  Nat.ceil (2 * (R_blk : ℝ) *
                    (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) *
                    (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) *
                      ((1000 * (g + 1) * D * a_sc : ℕ) : ℝ))))
                let E_cell_cap : ℕ := (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * H_en
                1 ≤ R_blk ∧ 1 ≤ R' ∧ 1 ≤ R ∧ 1 ≤ w_min ∧
                2 ≤ Nat.log 2 T + 1 ∧
                T ≤ 2 * R * a_sc ∧ R * a_sc ≤ T ∧
                w_min ≤ 2 * T / D ^ c ∧
                R_blk * (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1)) ≤ w_min ∧
                2 * R * (1000 * (g + 1) * D * a_sc) ≤ H_en ∧
                M_ch * E_B_tot_cap ≤ P * H_en ∧
                (∀ E_B : ℕ, E_B ≤ P * E_cell_cap →
                  3 * Nat.sqrt (2 * R' * E_B) + 3 ≤ w_min) ∧
                (∀ (nFrz : ℕ) (E_frz ext_frz w_frz : Fin nFrz → ℕ),
                  nFrz ≤ 2 * (W / (D * T)) →
                  (∀ a, E_frz a ≤ E_cell_cap) →
                  T * (∑ a : Fin nFrz, E_frz a) ≤ (1 + 5 * g) * 200 * W * H_en →
                  (∀ a, ext_frz a ≤ 100 * D * T) →
                  (∑ a : Fin nFrz, (ext_frz a) ^ 2) ≤ W * T →
                  (∀ a, w_frz a ≤ ext_frz a + 3 * Nat.sqrt (2 * R * E_frz a) +
                    M_ch * (2 * K_exp * U + 4) * w_min) →
                  nFrz ≤ C * W / (D * T) ∧
                  (∀ a, w_frz a ≤ C * D * T) ∧
                  (∑ a : Fin nFrz, (w_frz a) ^ 2) ≤ C * W * T ∧
                  (∑ a : Fin nFrz, (w_frz a : ℝ)) ≤ (C : ℝ) * (W : ℝ) / Real.sqrt (D : ℝ)) ∧
                (∀ (E_cell : ℕ), E_cell ≤ E_cell_cap →
                  2 * ((3 * Nat.sqrt (2 * (R_blk * b) * E_cell) + 3) +
                    K_exp * (3 * Nat.sqrt (2 * (R_blk * b) * E_cell) + 3) +
                    g * (3 * Nat.sqrt (2 * (R_blk * b) * (650000 * D ^ 2 * H_en)) + 3) +
                    (4 * K_exp * U + 4) * w_min) + 3 * w_min ≤ T / D ^ ℓ_ar) ∧
                (2 * w_min ≤ T / D ^ ℓ_ar) ∧
                (2 * Nat.log 2 (1 + K_exp + g + 2 * K_exp * U + 2) + 3 ≤ U) ∧
                (1 + K_exp + M_ch * (2 * (1 + K_exp + g + 2 * K_exp * U + 2) + 2 * K_exp * U) ≤ D ^ c) ∧
                (∀ (sumFrzAr sumSeamR : ℕ),
                  sumFrzAr ≤ C * W →
                  sumSeamR ≤ 11 * W →
                  (2 * Nat.log 2 (1 + K_exp + g + 2 * K_exp * U + 2) + 3) *
                    (sumFrzAr + 24 * sumSeamR + 6 * g * (W / (D * T)) * M_ch) +
                  (W / (D * T)) * M_ch * 6 * (1 + K_exp + g + 2 * K_exp * U + 2) * w_min +
                  (650000 * g * D * (W / T)) * U * M_ch * 4 * w_min ≤
                    C * W * (1 + Nat.log 2 D) ^ 2) := by
  intro c
  obtain ⟨D₀_7, C_7, hD0_7, hC7, hstep7⟩ := local_conc_step7.2.2 p g (ℓ_ar + 1) hg (by omega)
  let K_g : ℕ := 3 * (g + 1)
  have hKg_pos : 1 ≤ K_g := by dsimp only [K_g]; omega
  let D₀ : ℕ := max D₀_7 (max (1000 * (g + 1) ^ 2 + 1000) (2 * K_g + 10))
  let C : ℕ := (K_g + 1) ^ 2 * C_7
  refine ⟨D₀, C, by omega, Nat.mul_pos (Nat.pow_pos (by omega)) hC7, ?_⟩
  intro D hD M_ch U s_cell K_exp
  have hD7 : D₀_7 ≤ D := le_trans (le_max_left _ _) hD
  have hD_big : 1000 * (g + 1) ^ 2 + 1000 ≤ D :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD
  have hD_Kg : 2 * K_g + 10 ≤ D :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD
  obtain ⟨e_F, heF, hF_ge, hν_gt1, hstep7_b⟩ := hstep7 D hD7
  let F : ℕ := p ^ e_F
  let a_sc : ℕ := F ^ 3
  let M_gen : ℕ := 400000 * D ^ 2 * a_sc ^ 2
  let ν : ℕ := s_cell * M_gen
  have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : Nat.Prime p)
  have hF_pos : 1 ≤ F := Nat.one_le_pow _ _ (by omega)
  have hF_ge_Dpow : D ^ (1000 * (ℓ_ar + 2)) ≤ F := by
    have : ℓ_ar + 1 + 1 = ℓ_ar + 2 := by omega
    rw [← this]; exact le_trans (le_max_left _ _) hF_ge
  refine ⟨e_F, heF, by simpa only [show ℓ_ar + 1 + 1 = ℓ_ar + 2 by omega] using hF_ge, hν_gt1, ?_⟩
  intro b₀ hb₀
  let b₀' : ℕ := max b₀ (ν * F)
  have hb₀' : 1 ≤ b₀' := le_trans hb₀ (le_max_left _ _)
  obtain ⟨e_b, he_lt, hb_ge', hb_eq_FP, hT0_pos, hsel_b, hstep7_TW⟩ := hstep7_b b₀' hb₀'
  let b : ℕ := p ^ e_b
  let e_P : ℕ := e_b - e_F
  let P : ℕ := p ^ e_P
  let M_B_max : ℕ := Nat.floor (2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2)
  let T₀ : ℕ := 2 * a_sc * b * M_ch * D ^ c
  have hb_ge : b₀ ≤ b := le_trans (le_max_left _ _) hb_ge'
  have hν_le_P : ν ≤ P := by
    have h1 : ν * F ≤ p ^ e_b := le_trans (le_max_right _ _) hb_ge'
    rw [hb_eq_FP, mul_comm (p ^ e_F) (p ^ (e_b - e_F))] at h1
    exact Nat.le_of_mul_le_mul_right h1 hF_pos
  have hT0_ge2 : 2 ≤ T₀ := by
    have h1 : 1 ≤ a_sc * b * M_ch * D ^ c :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ _ hF_pos)
        (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega)))
        (Nat.one_le_pow _ _ (by omega))
    calc 2 = 2 * 1 := by ring
      _ ≤ 2 * (a_sc * b * M_ch * D ^ c) := Nat.mul_le_mul_left 2 h1
      _ = T₀ := by dsimp only [T₀]; ring
  refine ⟨e_b, he_lt, hb_ge, hb_eq_FP, hν_le_P, hT0_ge2, hsel_b, ?_⟩
  intro T W hT hW R_blk R' R H_en w_min E_B_tot_cap E_cell_cap
  obtain ⟨hRblk_pos, hR'_pos, hR_pos, hwmin_pos, hTR, hRT, hwmin_le, hsel_le_wmin,
    hA_plant, hB_plant, _hB_relay7, hFrz7, hAct7, h2wmin7, hSlots, hGlob7⟩ := hstep7_TW T W hT hW
  have hlogT_ge2 : 2 ≤ Nat.log 2 T + 1 := by
    have hT2 : 2 ≤ T := le_trans hT0_ge2 hT
    have : 1 ≤ Nat.log 2 T := Nat.le_log_of_pow_le (by norm_num) (by simpa using hT2)
    omega
  have hEcap_le : E_cell_cap ≤ K_g * ((2 * g + 2) * 700000 * D ^ 2 * H_en) := by
    have h1 : (1 + 5 * g) * (g + 1) ≤ K_g * (2 * g + 2) := by
      dsimp only [K_g]
      have : K_g * (2 * g + 2) = 6 * (g + 1) ^ 2 := by dsimp only [K_g]; ring
      nlinarith only [hg]
    calc E_cell_cap = ((1 + 5 * g) * (g + 1)) * (700000 * D ^ 2 * H_en) := by dsimp only [E_cell_cap]; ring
      _ ≤ (K_g * (2 * g + 2)) * (700000 * D ^ 2 * H_en) := Nat.mul_le_mul_right _ h1
      _ = K_g * ((2 * g + 2) * 700000 * D ^ 2 * H_en) := by ring
  have hB_relay : ∀ E_B : ℕ, E_B ≤ P * E_cell_cap → 3 * Nat.sqrt (2 * R' * E_B) + 3 ≤ w_min :=
    fun E_B hEB => p8b_B_relay g ℓ_ar D F b P M_ch R' T hD_big hF_pos hF_ge_Dpow
      (Nat.one_le_pow _ _ (by omega)) hb_eq_FP hT hRT (Nat.one_le_pow _ _ (by omega)) E_B hEB
  have hsqrt_Kg : 3 * Nat.sqrt (2 * R * K_g) ≤ w_min :=
    p8b_sqrt_Kg g ℓ_ar D F R T hD_big hF_pos hF_ge_Dpow hRT (le_trans (by omega : 1 ≤ T₀) hT)
  have hFrz_bds : ∀ (nFrz : ℕ) (E_frz ext_frz w_frz : Fin nFrz → ℕ),
      nFrz ≤ 2 * (W / (D * T)) →
      (∀ a, E_frz a ≤ E_cell_cap) →
      T * (∑ a : Fin nFrz, E_frz a) ≤ (1 + 5 * g) * 200 * W * H_en →
      (∀ a, ext_frz a ≤ 100 * D * T) →
      (∑ a : Fin nFrz, (ext_frz a) ^ 2) ≤ W * T →
      (∀ a, w_frz a ≤ ext_frz a + 3 * Nat.sqrt (2 * R * E_frz a) +
        M_ch * (2 * K_exp * U + 4) * w_min) →
      nFrz ≤ C * W / (D * T) ∧
      (∀ a, w_frz a ≤ C * D * T) ∧
      (∑ a : Fin nFrz, (w_frz a) ^ 2) ≤ C * W * T ∧
      (∑ a : Fin nFrz, (w_frz a : ℝ)) ≤ (C : ℝ) * (W : ℝ) / Real.sqrt (D : ℝ) :=
    fun nFrz E_frz ext_frz w_frz hnFrz hEfrz hSumE hext hSumExt hw =>
      p8b_frz_bounds g D C_7 M_ch U K_exp R H_en T W w_min E_cell_cap
        hg hD_Kg (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)) hwmin_pos
        rfl hEcap_le hsqrt_Kg hFrz7 nFrz E_frz ext_frz w_frz hnFrz hEfrz hSumE hext hSumExt hw
  have hsqrt_Kblk : 3 * Nat.sqrt (2 * (R_blk * b) * K_g) ≤ w_min := by
    have hle_R : R_blk * b ≤ R := by
      dsimp only [R, R']
      calc R_blk * b = R_blk * 1 * b := by ring
        _ ≤ R_blk * M_ch * b := Nat.mul_le_mul_right b (Nat.mul_le_mul_left R_blk (Nat.one_le_pow _ _ (by omega)))
    exact le_trans (Nat.mul_le_mul_left 3 (Nat.sqrt_le_sqrt
      (Nat.mul_le_mul_right K_g (Nat.mul_le_mul_left 2 hle_R)))) hsqrt_Kg
  have hAct_max : ∀ E_cell : ℕ, E_cell ≤ E_cell_cap →
      2 * ((3 * Nat.sqrt (2 * (R_blk * b) * E_cell) + 3) +
        K_exp * (3 * Nat.sqrt (2 * (R_blk * b) * E_cell) + 3) +
        g * (3 * Nat.sqrt (2 * (R_blk * b) * (650000 * D ^ 2 * H_en)) + 3) +
        (4 * K_exp * U + 4) * w_min) + 3 * w_min ≤ T / D ^ ℓ_ar :=
    fun E_cell hEc =>
      p8b_act_max g ℓ_ar D U K_exp R_blk b H_en T w_min E_cell_cap
        (by dsimp only [K_g] at hD_Kg; omega) (Nat.one_le_pow _ _ (by omega)) hEcap_le hsqrt_Kblk hAct7 E_cell hEc
  have h2wmin : 2 * w_min ≤ T / D ^ ℓ_ar :=
    le_trans h2wmin7 (Nat.div_le_div_left (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_pos (by omega)))
  have hlogK_U : 2 * Nat.log 2 (1 + K_exp + g + 2 * K_exp * U + 2) + 3 ≤ U :=
    p8b_log_Khub_le_U g D hg hD_big
  have hGlob : ∀ (sumFrzAr sumSeamR : ℕ),
      sumFrzAr ≤ C * W → sumSeamR ≤ 11 * W →
      (2 * Nat.log 2 (1 + K_exp + g + 2 * K_exp * U + 2) + 3) *
        (sumFrzAr + 24 * sumSeamR + 6 * g * (W / (D * T)) * M_ch) +
      (W / (D * T)) * M_ch * 6 * (1 + K_exp + g + 2 * K_exp * U + 2) * w_min +
      (650000 * g * D * (W / T)) * U * M_ch * 4 * w_min ≤
        C * W * (1 + Nat.log 2 D) ^ 2 :=
    fun sumFrzAr sumSeamR hFrzAr hSeamR =>
      p8b_glob_act g D C_7 M_ch U K_exp T W w_min sumFrzAr sumSeamR hGlob7 hFrzAr hSeamR
  exact ⟨hRblk_pos, hR'_pos, hR_pos, hwmin_pos, hlogT_ge2, hTR, hRT, hwmin_le,
    hsel_le_wmin, hA_plant, hB_plant, hB_relay, hFrz_bds, hAct_max, h2wmin, hlogK_U, hSlots, hGlob⟩

end SimpleOmega94.LocalConcStep8

theorem solution :
    let twoPt := Classical.choose SimpleOmega94.cauchy_cluster_fusion
    ((∀ (e' g : ℕ) (x : SimpleOmega94.StrictPart g) (b : SimpleOmega94.StrictPart e'),
        e' < g → twoPt e' g 0 ⟨∅, by simp⟩ x b = 0) ∧
     (∀ (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
        (S : ℕ) (ζ : Fin S → K) (_hζ : Function.Injective ζ)
        (activeB : Finset (Fin S)) (e_seam o_c : Fin S)
        (_he : e_seam ∈ activeB) (_ho : o_c ∈ activeB) (_hne : e_seam ≠ o_c)
        (R' m_B E'_B : ℕ) (E_B : Fin S → ℕ),
        E_B e_seam = 0 →
        (∀ u : Fin S, u ∉ activeB → E_B u = 0) →
        let E_tot := ∑ u ∈ activeB, E_B u
        ∃ (bValid : Fin S → Fin (E_tot + 3 * m_B + 1) → Bool)
          (bCoeff : Fin S → Fin (E_tot + 3 * m_B + 1) → K),
          (∀ (u : Fin S) (e' : Fin (E_tot + 3 * m_B + 1)), bValid u e' = true →
            let E''_B : Fin S → ℕ := fun w => if w = u then e'.1 else E_B w
            u ∈ activeB.erase e_seam ∧
            E''_B e_seam = 0 ∧
            (∀ w : Fin S, w ∉ activeB → E''_B w = 0) ∧
            (∀ c_w : ℕ, 3 ≤ c_w →
              E''_B o_c + c_w * (∑ w ∈ activeB.erase o_c, E''_B w) ≤
                E_B o_c + c_w * (∑ w ∈ activeB.erase o_c, E_B w) + c_w * m_B)) ∧
          ∀ (I_B : ∀ u : Fin S, SimpleOmega94.StrictPartPow (2 * R') (E_B u))
            (w_B : SimpleOmega94.StrictPartPow (2 * R') m_B),
            (∀ (u : Fin S) (r : Fin R'),
              (∑ i ∈ (I_B u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
              (∑ i ∈ (I_B u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
            (∀ r : Fin R',
              (∑ i ∈ w_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
              (∑ i ∈ w_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
            (∑ F_B : SimpleOmega94.StrictPartPow (2 * R') E'_B,
              if ∀ r : Fin R',
                  (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                  (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                (∏ sp' : Fin (2 * R'),
                  (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1))
                    (∑ i ∈ w_B.1 sp', (2 * i + 1)) 0
                    ⟨∅, by simp⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
                (∏ sp' : Fin (2 * R'),
                  SimpleOmega94.pfaffianList (SimpleOmega94.cauchyPairEntry ζ)
                    (SimpleOmega94.cauchyVerts
                      (m := fun w => if w = e_seam then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                        else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                      (fun w => if hw : w = e_seam then ⟨F_B.1 sp', by simp [hw]⟩
                        else ⟨(I_B w).1 sp', by simp [hw]⟩)))
              else 0) =
            ∑ u ∈ activeB.erase e_seam,
              ∑ e' : Fin (E_tot + 3 * m_B + 1),
                if bValid u e' = true then
                  bCoeff u e' *
                  (∑ F_out : SimpleOmega94.StrictPartPow (2 * R') e'.1,
                    if ∀ r : Fin R',
                        (∑ i ∈ F_out.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                        (∑ i ∈ F_out.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                      (∏ sp' : Fin (2 * R'),
                        (twoPt (∑ i ∈ F_out.1 sp', (2 * i + 1))
                          (∑ i ∈ w_B.1 sp', (2 * i + 1))
                          (∑ i ∈ (I_B u).1 sp', (2 * i + 1))
                          ⟨(I_B u).1 sp', rfl⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_out.1 sp', rfl⟩ : K)) *
                      (∏ sp' : Fin (2 * R'),
                        SimpleOmega94.pfaffianList (SimpleOmega94.cauchyPairEntry ζ)
                          (SimpleOmega94.cauchyVerts
                            (m := fun w => if w = u then ∑ i ∈ F_out.1 sp', (2 * i + 1)
                              else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                            (fun w => if hw : w = u then ⟨F_out.1 sp', by simp [hw]⟩
                              else ⟨(I_B w).1 sp', by simp [hw]⟩)))
                    else 0)
                else 0)) ∧
    ((∀ (p : ℕ) [Fact (Nat.Prime p)] (g ℓ_ar : ℕ), 1 ≤ g → 1 ≤ ℓ_ar →
        let c : ℕ := 2 * (ℓ_ar + 1) + 25
        ∃ (D₀ C : ℕ), 1 ≤ D₀ ∧ 1 ≤ C ∧
          ∀ (D : ℕ), D₀ ≤ D →
            let M_ch : ℕ := D ^ (2 * (ℓ_ar + 1) + 10)
            let U : ℕ := D ^ 4
            let s_cell : ℕ := 1 + 100 * D + g
            let K_exp : ℕ := 1300000 * g * D ^ 2 + 1
            ∃ (e_F : ℕ),
              let F : ℕ := p ^ e_F
              let a_sc : ℕ := F ^ 3
              let M_gen : ℕ := 400000 * D ^ 2 * a_sc ^ 2
              let ν : ℕ := s_cell * M_gen
              1 ≤ e_F ∧
              max (D ^ (1000 * (ℓ_ar + 2))) (10000 * (g + 1) * D) ≤ F ∧
              1 < ν ∧
              ∀ (b₀ : ℕ), 1 ≤ b₀ →
                ∃ (e_b : ℕ),
                  let b : ℕ := p ^ e_b
                  let e_P : ℕ := e_b - e_F
                  let P : ℕ := p ^ e_P
                  let M_B_max : ℕ := Nat.floor (2 * ((b : ℝ) * (4 * Real.log 2) / SimpleOmega94.lambdaConst) ^ 2)
                  let T₀ : ℕ := 2 * a_sc * b * M_ch * D ^ c
                  e_F < e_b ∧ b₀ ≤ b ∧ b = F * P ∧ ν ≤ P ∧ 2 ≤ T₀ ∧
                  (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1)) * D ^ c ≤ b ∧
                  ∀ (T W : ℕ), T₀ ≤ T → 1 ≤ W →
                    let R_blk : ℕ := T / (a_sc * b * M_ch)
                    let R' : ℕ := R_blk * M_ch
                    let R : ℕ := R' * b
                    let H_en : ℕ := R * a_sc ^ 2
                    let w_min : ℕ := (T + D ^ c - 1) / D ^ c
                    let E_B_tot_cap : ℕ :=
                      Nat.ceil (2 * (R_blk : ℝ) *
                        (2 * ((b : ℝ) * (2 * Real.log 2) / SimpleOmega94.lambdaConst) ^ 2) *
                        (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) *
                          ((1000 * (g + 1) * D * a_sc : ℕ) : ℝ))))
                    let E_cell_cap : ℕ := (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * H_en
                    1 ≤ R_blk ∧ 1 ≤ R' ∧ 1 ≤ R ∧ 1 ≤ w_min ∧
                    2 ≤ Nat.log 2 T + 1 ∧
                    T ≤ 2 * R * a_sc ∧ R * a_sc ≤ T ∧
                    w_min ≤ 2 * T / D ^ c ∧
                    R_blk * (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1)) ≤ w_min ∧
                    2 * R * (1000 * (g + 1) * D * a_sc) ≤ H_en ∧
                    M_ch * E_B_tot_cap ≤ P * H_en ∧
                    (∀ E_B : ℕ, E_B ≤ P * E_cell_cap →
                      3 * Nat.sqrt (2 * R' * E_B) + 3 ≤ w_min) ∧
                    (∀ (nFrz : ℕ) (E_frz ext_frz w_frz : Fin nFrz → ℕ),
                      nFrz ≤ 2 * (W / (D * T)) →
                      (∀ a, E_frz a ≤ E_cell_cap) →
                      T * (∑ a : Fin nFrz, E_frz a) ≤ (1 + 5 * g) * 200 * W * H_en →
                      (∀ a, ext_frz a ≤ 100 * D * T) →
                      (∑ a : Fin nFrz, (ext_frz a) ^ 2) ≤ W * T →
                      (∀ a, w_frz a ≤ ext_frz a + 3 * Nat.sqrt (2 * R * E_frz a) +
                        M_ch * (2 * K_exp * U + 4) * w_min) →
                      nFrz ≤ C * W / (D * T) ∧
                      (∀ a, w_frz a ≤ C * D * T) ∧
                      (∑ a : Fin nFrz, (w_frz a) ^ 2) ≤ C * W * T ∧
                      (∑ a : Fin nFrz, (w_frz a : ℝ)) ≤ (C : ℝ) * (W : ℝ) / Real.sqrt (D : ℝ)) ∧
                    (∀ (E_cell : ℕ), E_cell ≤ E_cell_cap →
                      2 * ((3 * Nat.sqrt (2 * (R_blk * b) * E_cell) + 3) +
                        K_exp * (3 * Nat.sqrt (2 * (R_blk * b) * E_cell) + 3) +
                        g * (3 * Nat.sqrt (2 * (R_blk * b) * (650000 * D ^ 2 * H_en)) + 3) +
                        (4 * K_exp * U + 4) * w_min) + 3 * w_min ≤ T / D ^ ℓ_ar) ∧
                    (2 * w_min ≤ T / D ^ ℓ_ar) ∧
                    (2 * Nat.log 2 (1 + K_exp + g + 2 * K_exp * U + 2) + 3 ≤ U) ∧
                    (1 + K_exp + M_ch * (2 * (1 + K_exp + g + 2 * K_exp * U + 2) + 2 * K_exp * U) ≤ D ^ c) ∧
                    (∀ (sumFrzAr sumSeamR : ℕ),
                      sumFrzAr ≤ C * W →
                      sumSeamR ≤ 11 * W →
                      (2 * Nat.log 2 (1 + K_exp + g + 2 * K_exp * U + 2) + 3) *
                        (sumFrzAr + 24 * sumSeamR + 6 * g * (W / (D * T)) * M_ch) +
                      (W / (D * T)) * M_ch * 6 * (1 + K_exp + g + 2 * K_exp * U + 2) * w_min +
                      (650000 * g * D * (W / T)) * U * M_ch * 4 * w_min ≤
                        C * W * (1 + Nat.log 2 D) ^ 2)) ∧
     (∀ (K_c x : ℕ), 1 ≤ K_c → 2 ^ (2 * K_c + 20) ≤ x →
        K_c * (Nat.log 2 x + 1) ≤ x / 4) ∧
     (∀ (r₀ E : ℕ), Fintype.card (SimpleOmega94.StrictPartPow (2 * r₀) E) ≤ 2 ^ (3 * Nat.sqrt (2 * r₀ * E) + 3))) :=
  ⟨⟨SimpleOmega94.LocalConcStep8.part8a_twoPt_zero_lt,
    fun p _ K _ _ S ζ hζ activeB e_seam o_c he ho hne R' m_B E'_B E_B hEB_e hsupp =>
      SimpleOmega94.LocalConcStep8.part8a_seam_elim_B_pure p K S ζ hζ activeB e_seam o_c
        he ho hne R' m_B E'_B E_B hEB_e hsupp⟩,
   ⟨fun p _ g ℓ_ar hg hℓ => SimpleOmega94.LocalConcStep8.part8b_scaled_bounds p g ℓ_ar hg hℓ,
    SimpleOmega94.LocalConcStep8.part8b_log_div4,
    SimpleOmega94.LocalConcStep8.part8b_strictPartPow_card⟩⟩
