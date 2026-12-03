-- Prove2me | solution 1 for CycleLengthsExp.WellSpread.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T20:32:53.01909+00:00
-- url     : https://prove2.me/submissions/82b2563a-d8ad-4f39-96bb-f51f484441c9

import Mathlib
import Definitions.hex_b1.hex_1a.Def_CycleLengthsExp_WellSpread_Setting

open CycleLengthsExp.WellSpread

/-- Ball growth in a `(k, α)`-expander: `|B(v, r)| ≥ min k (1 + α)^r`. -/
theorem cl21_ball_growth {n : ℕ} (G : SimpleGraph (Fin n)) (k α : ℝ) (hα : 0 < α)
    (hG : IsKAlphaExpander k α G) (v : Fin n) (r : ℕ) :
    min k ((1 + α) ^ r) ≤ ((ball G v r).ncard : ℝ) := by
  induction r with
  | zero =>
    have h0 : ball G v 0 = {v} := by
      ext w
      simp only [ball, Set.mem_singleton_iff, Nat.le_zero]
      constructor
      · rintro ⟨q, hq⟩
        exact (SimpleGraph.Walk.eq_of_length_eq_zero hq).symm
      · rintro rfl
        exact ⟨SimpleGraph.Walk.nil, rfl⟩
    rw [h0, Set.ncard_singleton]
    simp
  | succ r ih =>
    have hsub : ball G v r ⊆ ball G v (r + 1) := by
      rintro w ⟨q, hq⟩
      exact ⟨q, by omega⟩
    have hN : extNbhd G (ball G v r) ⊆ ball G v (r + 1) := by
      rintro w ⟨-, x, ⟨q, hq⟩, hxw⟩
      refine ⟨q.concat hxw, ?_⟩
      rw [SimpleGraph.Walk.length_concat]
      omega
    have hdisj : Disjoint (ball G v r) (extNbhd G (ball G v r)) := by
      rw [Set.disjoint_left]
      intro w hw hw'
      exact hw'.1 hw
    have hU := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
    have hle := Set.ncard_le_ncard (Set.union_subset hsub hN) (Set.toFinite _)
    have hmono := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hle' : ((ball G v r).ncard : ℝ) + (extNbhd G (ball G v r)).ncard
        ≤ (ball G v (r + 1)).ncard := by
      exact_mod_cast hU ▸ hle
    by_cases hk : k ≤ ((ball G v r).ncard : ℝ)
    · have : ((ball G v r).ncard : ℝ) ≤ (ball G v (r + 1)).ncard := by exact_mod_cast hmono
      exact (min_le_left _ _).trans (hk.trans this)
    · rw [not_le] at hk
      have hexp := hG _ hk.le
      have hpow : (1 + α) ^ r ≤ ((ball G v r).ncard : ℝ) := by
        rcases min_cases k ((1 + α) ^ r) with ⟨hm, -⟩ | ⟨hm, -⟩
        · rw [hm] at ih; linarith
        · rwa [hm] at ih
      refine (min_le_right _ _).trans ?_
      rw [pow_succ]
      nlinarith

/-- Balls of radius `r` around two vertices more than `2r` apart on a shortest walk are disjoint. -/
theorem cl21_ball_disjoint {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} (p : G.Walk u v)
    (hp : p.length = G.dist u v) (r i j : ℕ) (hij : i + 2 * r < j) (hj : j ≤ p.length) :
    Disjoint (ball G (p.getVert i) r) (ball G (p.getVert j) r) := by
  rw [Set.disjoint_left]
  rintro w ⟨q1, hq1⟩ ⟨q2, hq2⟩
  have := SimpleGraph.dist_le (((p.take i).append q1).append (q2.reverse.append (p.drop j)))
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
    SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length] at this
  omega

theorem solution (n : ℕ) (G : SimpleGraph (Fin n)) (δ α : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hG : CycleLengthsExp.WellSpread.IsKAlphaExpander (δ * n) α G) (u v : Fin n)
    (huv : G.Reachable u v) :
    (G.dist u v : ℝ) ≤ 7 / (δ * α) * Real.logb 2 n := by
  classical
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact u.elim0)
  rcases hn1.eq_or_lt with h1 | h2
  · subst h1
    have : u = v := Subsingleton.elim _ _
    subst this
    simp
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast h2
  set L := Real.logb 2 n with hLdef
  have hL : 1 ≤ L := by
    rw [hLdef, Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    simpa using hnR
  set r : ℕ := ⌈L / α⌉₊ with hrdef
  have hr1 : (r:ℝ) < L / α + 1 := Nat.ceil_lt_add_one (by positivity)
  have hr2 : L / α ≤ r := Nat.le_ceil _
  have hr2' : L ≤ α * r := by rw [div_le_iff₀ hα0] at hr2; linarith
  have hr1' : α * r < L + α := by
    have := mul_lt_mul_of_pos_left hr1 hα0
    rwa [mul_add, mul_div_cancel₀ _ hα0.ne', mul_one] at this
  have hpow : (n:ℝ) ≤ (1 + α) ^ r := by
    have h2a : (2:ℝ) ^ α ≤ 1 + α := by
      have := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) hα0.le hα1
      norm_num at this
      linarith
    calc (n:ℝ) = (2:ℝ) ^ L := (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
      _ ≤ (2:ℝ) ^ (α * r) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hr2'
      _ = ((2:ℝ) ^ α) ^ r := by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ ≤ (1 + α) ^ r := pow_le_pow_left₀ (by positivity) h2a r
  have hball : ∀ x, δ * n ≤ ((ball G x r).ncard : ℝ) := by
    intro x
    have hb := cl21_ball_growth G (δ * n) α hα0 hG x r
    have hmin : min (δ * n) ((1 + α) ^ r) = δ * n := min_eq_left (by nlinarith)
    linarith
  obtain ⟨p, hp⟩ := huv.exists_walk_length_eq_dist
  set d := G.dist u v with hd
  set s := 2 * r + 1 with hs
  set m := d / s + 1 with hm
  let B : ℕ → Finset (Fin n) := fun j => (ball G (p.getVert (j * s)) r).toFinset
  have hdisj : ((Finset.range m : Finset ℕ) : Set ℕ).PairwiseDisjoint B := by
    have key : ∀ i j, i < j → j < m → Disjoint (B i) (B j) := by
      intro i j hij hjm
      have hjd : j * s ≤ d := by
        have : j ≤ d / s := by omega
        calc j * s ≤ d / s * s := Nat.mul_le_mul_right _ this
          _ ≤ d := Nat.div_mul_le_self d s
      have hsep : i * s + 2 * r < j * s := by
        have : (i + 1) * s ≤ j * s := Nat.mul_le_mul_right _ hij
        nlinarith
      simp only [B, Set.disjoint_toFinset]
      exact cl21_ball_disjoint p hp r _ _ hsep (by omega)
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h (by simpa using hj)
    · exact (key j i h (by simpa using hi)).symm
  have hcard := Finset.card_biUnion hdisj
  have hle : ((Finset.range m).biUnion B).card ≤ n := by
    simpa using Finset.card_le_univ ((Finset.range m).biUnion B)
  have hsum : (m : ℝ) * (δ * n) ≤ n := by
    have h1 : (m : ℝ) * (δ * n) ≤ ∑ j ∈ Finset.range m, ((B j).card : ℝ) := by
      have : ∀ j ∈ Finset.range m, δ * n ≤ ((B j).card : ℝ) := by
        intro j _
        simpa [B, Set.ncard_eq_toFinset_card'] using hball (p.getVert (j * s))
      simpa using Finset.card_nsmul_le_sum (Finset.range m) (fun j => ((B j).card : ℝ)) _ this
    have h2 : (∑ j ∈ Finset.range m, ((B j).card : ℝ)) ≤ n := by
      rw [← Nat.cast_sum, ← hcard]; exact_mod_cast hle
    linarith
  have hmδ : (m : ℝ) * δ ≤ 1 := by
    have hnpos : (0:ℝ) < n := by linarith
    nlinarith
  have hdlt : d < s * m := Nat.lt_mul_div_succ d (by omega)
  have hdR : (d : ℝ) < s * m := by exact_mod_cast hdlt
  have hsR : (s : ℝ) = 2 * r + 1 := by simp [hs]
  have hdδ : (d : ℝ) * δ ≤ s := by
    have : (d:ℝ) * δ ≤ s * m * δ := by nlinarith
    nlinarith
  have hsα : (s : ℝ) * α ≤ 7 * L := by rw [hsR]; nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith
