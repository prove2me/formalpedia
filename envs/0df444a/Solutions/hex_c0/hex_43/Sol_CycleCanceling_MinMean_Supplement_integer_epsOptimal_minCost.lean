-- Prove2me | solution 1 for CycleCanceling.MinMean.Supplement.integer_epsOptimal_minCost
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:19:01.497177+00:00
-- url     : https://prove2.me/submissions/4d10bd80-148a-44ec-bb37-6277e744ffb9

import Mathlib
import Definitions.hex_7a.hex_9a.Def_CycleCanceling_MinMean_EpsOptimal

open CycleCanceling
open CycleCanceling.MinMean

/-- Theorem 3.2 [5], p. 877: the strict integer-cost optimality threshold.
Capacities and both the given and competing circulations are real-valued.
No restriction on n: the source's m ≥ n ≥ 2 convention is for time bounds only. -/
theorem solution
    {V : Type*} [Fintype V] [DecidableEq V] (N : CircNetwork V)
    (hInt : ∀ v w, (v, w) ∈ N.E → ∃ z : ℤ, N.c v w = (z : ℝ))
    (f : V → V → ℝ) (ε : ℝ)
    (hε : IsEpsOptimal N f ε) (hsmall : ε < 1 / (Fintype.card V : ℝ)) :
    IsMinCost N f := by
      obtain ⟨hf, hε0, p, hp⟩ := hε
      refine ⟨hf, fun g hg => ?_⟩
      have hgap : ∃ t : ℝ, ∀ v, Int.fract (p v - t) < 1 - ε := by
        rcases isEmpty_or_nonempty V with hV | hV
        · exact ⟨0, fun v => (hV.false v).elim⟩
        have w0 : V := hV.some
        have hn : (0 : ℝ) < (Fintype.card V : ℝ) := by
          have := Fintype.card_pos (α := V); exact_mod_cast this
        have hnε : (Fintype.card V : ℝ) * ε < 1 := by
          rw [lt_div_iff₀ hn] at hsmall; linarith
        have hε1 : ε < 1 := by
          have : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
            have := Fintype.card_pos (α := V); exact_mod_cast this
          nlinarith
        have claim : ∃ w, ∀ v, ¬ (0 < Int.fract (p w - p v) ∧ Int.fract (p w - p v) ≤ ε) := by
          by_contra H
          push Not at H
          choose σ hσ using H
          let seq : ℕ → V := fun k => σ^[k] w0
          have hseq : ∀ k, seq (k + 1) = σ (seq k) := fun k => Function.iterate_succ_apply' σ k w0
          obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
            (fun k : Fin (Fintype.card V + 1) => seq k) (by simp)
          have main : ∀ i j : ℕ, i < j → j ≤ Fintype.card V → seq i = seq j → False := by
            intro i j hij hjn hij'
            set L := j - i with hL
            let P : ℕ → ℝ := fun k => p (seq (i + k))
            have htel := Finset.sum_range_sub' P L
            have hPL : P L = P 0 := by
              simp only [P]; rw [add_zero, hL, Nat.add_sub_cancel' hij.le, hij']
            rw [hPL, sub_self] at htel
            have hsplit : ∀ k, P k - P (k + 1) = Int.fract (P k - P (k+1)) + (⌊P k - P (k+1)⌋ : ℝ) := by
              intro k; have := Int.floor_add_fract (P k - P (k+1)); linarith
            rw [Finset.sum_congr rfl (fun k _ => hsplit k), Finset.sum_add_distrib] at htel
            have hd : ∀ k, 0 < Int.fract (P k - P (k+1)) ∧ Int.fract (P k - P (k+1)) ≤ ε := by
              intro k
              have : seq (i + (k + 1)) = σ (seq (i + k)) := by rw [← add_assoc]; exact hseq _
              simp only [P]; rw [this]; exact hσ _
            have hpos : 0 < ∑ k ∈ Finset.range L, Int.fract (P k - P (k+1)) := by
              apply Finset.sum_pos (fun k _ => (hd k).1)
              exact ⟨0, by simp; omega⟩
            have hle : ∑ k ∈ Finset.range L, Int.fract (P k - P (k+1)) ≤ L * ε := by
              have := Finset.sum_le_sum (s := Finset.range L) (fun k _ => (hd k).2)
              simpa using this
            have hLn : (L : ℝ) ≤ Fintype.card V := by
              have : L ≤ Fintype.card V := by omega
              exact_mod_cast this
            have hlt1 : ∑ k ∈ Finset.range L, Int.fract (P k - P (k+1)) < 1 := by
              have : (L : ℝ) * ε ≤ Fintype.card V * ε := mul_le_mul_of_nonneg_right hLn hε0
              linarith
            set M : ℤ := ∑ k ∈ Finset.range L, ⌊P k - P (k+1)⌋ with hM
            have hMcast : (M : ℝ) = ∑ k ∈ Finset.range L, (⌊P k - P (k+1)⌋ : ℝ) := by
              rw [hM]; push_cast; rfl
            rw [← hMcast] at htel
            have h1 : (0 : ℝ) < ((-M : ℤ) : ℝ) := by push_cast; linarith
            have h2 : ((-M : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
            have h1' : (0 : ℤ) < -M := by exact_mod_cast h1
            have h2' : -M < (1 : ℤ) := by exact_mod_cast h2
            omega
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
          · exact main a b h (by omega) heq
          · exact main b a h (by omega) heq.symm
        obtain ⟨w, hw⟩ := claim
        refine ⟨p w, fun v => ?_⟩
        by_contra hcon
        push Not at hcon
        have hne : Int.fract (p v - p w) ≠ 0 := by intro h0; rw [h0] at hcon; linarith
        have := Int.fract_neg hne
        rw [neg_sub] at this
        apply hw v
        constructor
        · rw [this]; linarith [Int.fract_lt_one (p v - p w)]
        · rw [this]; linarith
      obtain ⟨t, ht⟩ := hgap
      set q : V → ℝ := fun v => (⌊p v - t⌋ : ℝ) with hqdef
      have hq : ∀ v w, (v, w) ∈ N.E → 0 < resCap N f v w → 0 ≤ N.c v w + q v - q w := by
        intro v w hvw hres
        have h1 := hp v w hvw hres
        unfold reducedCost at h1
        obtain ⟨z, hz⟩ := hInt v w hvw
        have key : (-1 : ℝ) < N.c v w + q v - q w := by
          have := Int.fract_nonneg (p w - t)
          have := ht v
          simp only [q]
          have e1 := Int.floor_add_fract (p v - t)
          have e2 := Int.floor_add_fract (p w - t)
          linarith
        have h3 : (-1 : ℤ) < z + ⌊p v - t⌋ - ⌊p w - t⌋ := by
          have : ((-1 : ℤ) : ℝ) < ((z + ⌊p v - t⌋ - ⌊p w - t⌋ : ℤ) : ℝ) := by
            push_cast; rw [← hz]; exact key
          exact_mod_cast this
        have h4 : (0 : ℤ) ≤ z + ⌊p v - t⌋ - ⌊p w - t⌋ := by omega
        have h5 : (0:ℝ) ≤ ((z + ⌊p v - t⌋ - ⌊p w - t⌋ : ℤ) : ℝ) := by exact_mod_cast h4
        push_cast at h5; rw [hz]; simpa [q] using h5
      have hterm : ∀ a ∈ N.E, 0 ≤ (N.c a.1 a.2 + q a.1 - q a.2) * (g a.1 a.2 - f a.1 a.2) := by
        rintro ⟨v, w⟩ ha
        simp only
        rcases le_or_gt (g v w - f v w) 0 with hle | hlt
        · rcases eq_or_lt_of_le hle with heq | hlt'
          · rw [heq]; simp
          · have hwv : (w, v) ∈ N.E := (N.symm v w).1 ha
            have hres : 0 < resCap N f w v := by
              unfold resCap
              have := hg.1 w v hwv; have := hg.2.1 v w ha; have := hf.2.1 v w ha; linarith
            have h6 := hq w v hwv hres
            have hc := N.cost_antisymm v w ha
            nlinarith
        · have hres : 0 < resCap N f v w := by
            unfold resCap; have := hg.1 v w ha; linarith
          exact mul_nonneg (hq v w ha hres) hlt.le
      have conv : ∀ F : V × V → ℝ, ∑ a ∈ N.E, F a = ∑ v, ∑ w, if (v, w) ∈ N.E then F (v, w) else 0 := by
        intro F
        rw [← Fintype.sum_prod_type (fun x => if x ∈ N.E then F x else 0), Finset.sum_ite_mem,
          Finset.univ_inter]
      have hpot : ∀ φ : V → V → ℝ, IsCirculation N φ →
          ∑ a ∈ N.E, (q a.1 - q a.2) * φ a.1 a.2 = 0 := by
        intro φ hφ
        rw [conv]
        have c1 : ∀ v, ∑ w, (if (v, w) ∈ N.E then φ v w else 0) = 0 := by
          intro v
          rw [← Finset.sum_filter]
          have := hφ.2.2 v
          rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← this]
          apply Finset.sum_congr rfl
          intro w hw
          rw [Finset.mem_filter] at hw
          rw [hφ.2.1 v w hw.2, neg_neg]
        have c2 : ∀ w, ∑ v, (if (v, w) ∈ N.E then φ v w else 0) = 0 := by
          intro w
          rw [← Finset.sum_filter, ← hφ.2.2 w]
          apply Finset.sum_congr
          · ext v; simp [N.symm v w]
          · intros; rfl
        have e : ∀ v w, (if (v, w) ∈ N.E then (q (v, w).1 - q (v, w).2) * φ (v, w).1 (v, w).2 else 0)
            = q v * (if (v, w) ∈ N.E then φ v w else 0) - q w * (if (v, w) ∈ N.E then φ v w else 0) := by
          intro v w; split_ifs <;> simp; ring
        simp_rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum, c1]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, c2]
        simp
      have hsum : 0 ≤ ∑ a ∈ N.E, N.c a.1 a.2 * (g a.1 a.2 - f a.1 a.2) := by
        have e : ∑ a ∈ N.E, N.c a.1 a.2 * (g a.1 a.2 - f a.1 a.2)
            = ∑ a ∈ N.E, (N.c a.1 a.2 + q a.1 - q a.2) * (g a.1 a.2 - f a.1 a.2)
              - (∑ a ∈ N.E, (q a.1 - q a.2) * g a.1 a.2 - ∑ a ∈ N.E, (q a.1 - q a.2) * f a.1 a.2) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intros; ring
        rw [e, hpot g hg, hpot f hf]
        simpa using Finset.sum_nonneg hterm
      unfold cost
      have : ∑ a ∈ N.E, N.c a.1 a.2 * (g a.1 a.2 - f a.1 a.2)
          = ∑ a ∈ N.E, N.c a.1 a.2 * g a.1 a.2 - ∑ a ∈ N.E, N.c a.1 a.2 * f a.1 a.2 := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intros; ring
      linarith
