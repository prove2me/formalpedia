-- Prove2me | solution 1 for XOSMax.Supplement.lemma_16
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:52:16.162669+00:00
-- url     : https://prove2.me/submissions/bdbbe230-6336-4814-9bab-0cb219ab5f1a

import Mathlib
import Definitions.hex_6f.hex_2d.Def_XOSMax_Supplement_RandomizedProg

open XOSMax
open XOSMax.Supplement

open XOSMax OracleProg

/-- **Lemma 16.** If `S` is uniform among the `s`-subsets of `[n]`, every possibly randomized
oracle algorithm that always finds a query `X ⊆ S` with `|X| ≥ t` uses at least
`δ (n/s)^t` queries with probability at least `1-δ`
(Filmus, Kawase, Kobayashi & Yamaguchi, arXiv:1811.09045v3, Lemma 16, p.10).

**Formalization Note** "Find" means that some oracle call returns `1`, exactly as in the proof; an
output-only reading is false. The outer finite average is over uniform `s`-subsets, while the inner
sum is over the algorithm's coins. The algorithm distribution is fixed before the hidden set `S`.
-/
theorem solution (n s t : ℕ) (ht : 1 ≤ t) (hts : t ≤ s) (hsn : s ≤ n)
    (A : RandomizedProg (Fin n) (Finset (Fin n)))
    (hfind : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, ∀ p ∈ A.support,
      ∃ q ∈ (trace (hardInstance S t) p).toFinset, q.2 = 1) :
    ∀ δ : ℝ, 0 < δ → δ < 1 →
      1 - δ ≤
        (1 / ((Finset.univ : Finset (Fin n)).powersetCard s).card) *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            ∑' p, (A p).toReal *
              if δ * Real.rpow ((n : ℝ) / s) t ≤ queries (hardInstance S t) p
              then 1 else 0 := by
                intro δ hδ0 hδ1
                have key : ∀ (p : OracleProg (Fin n) (Finset (Fin n))) (S : Finset (Fin n)),
                    (∃ q ∈ trace (hardInstance S t) p, q.2 = 1) →
                    ∃ i, i < queries (hardInstance S t) p ∧
                      ((trace (fun _ => (0:ℝ)) p).getD i (∅, 0)).1 ⊆ S ∧
                      t ≤ ((trace (fun _ => (0:ℝ)) p).getD i (∅, 0)).1.card := by
                  intro p
                  induction p with
                  | ret a => intro S h; simp [trace] at h
                  | step p ih => intro S h; simpa [trace, queries] using ih S (by simpa [trace] using h)
                  | query X k ih =>
                    intro S h
                    by_cases hX : X ⊆ S ∧ t ≤ X.card
                    · exact ⟨0, by simp [queries, trace], by simpa [trace] using hX.1, by simpa [trace] using hX.2⟩
                    · have h0 : hardInstance S t X = 0 := by simp [hardInstance, hX]
                      simp only [trace, h0, List.mem_cons] at h
                      obtain ⟨q, hq | hq, hq1⟩ := h
                      · subst hq; simp at hq1
                      · obtain ⟨i, hi1, hi2, hi3⟩ := ih 0 S ⟨q, hq, hq1⟩
                        refine ⟨i+1, ?_, ?_, ?_⟩
                        · simp only [queries, trace, h0, List.length_cons]; simpa [queries] using hi1
                        · simpa [trace] using hi2
                        · simpa [trace] using hi3
                have fiber : ∀ X : Finset (Fin n),
                    (((Finset.univ : Finset (Fin n)).powersetCard s).filter (fun S => X ⊆ S ∧ t ≤ X.card)).card
                      ≤ (n - t).choose (s - t) := by
                  intro X
                  by_cases hX : t ≤ X.card
                  · obtain ⟨Y, hYX, hY⟩ := Finset.exists_subset_card_eq hX
                    calc _ ≤ (((Finset.univ : Finset (Fin n)).powersetCard s).filter (fun S => Y ⊆ S)).card := by
                          apply Finset.card_le_card
                          intro S; simp only [Finset.mem_filter]
                          exact fun ⟨h1, h2, _⟩ => ⟨h1, hYX.trans h2⟩
                      _ = (n - t).choose (s - t) := by
                          rw [Finset.card_filter_powersetCard_subset Y _ s (Finset.subset_univ _) (by omega)]
                          simp [hY]
                  · simp [hX]
                have dfac : ∀ t : ℕ, s.descFactorial t * n ^ t ≤ n.descFactorial t * s ^ t := by
                  intro t
                  induction t with
                  | zero => simp
                  | succ t ih =>
                    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
                    have : (s - t) * n ≤ (n - t) * s := by
                      rcases le_or_gt t s with h | h
                      · have h1 : (s - t) * n = s * n - t * n := Nat.sub_mul _ _ _
                        have h2 : (n - t) * s = n * s - t * s := Nat.sub_mul _ _ _
                        rw [h1, h2, Nat.mul_comm s n]
                        exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hsn) _
                      · simp [Nat.sub_eq_zero_of_le h.le]
                    calc (s - t) * s.descFactorial t * (n ^ t * n)
                        = (s.descFactorial t * n ^ t) * ((s - t) * n) := by ring
                      _ ≤ (n.descFactorial t * s ^ t) * ((n - t) * s) := Nat.mul_le_mul ih this
                      _ = (n - t) * n.descFactorial t * (s ^ t * s) := by ring
                have chooseBound : n ^ t * (n - t).choose (s - t) ≤ s ^ t * n.choose s := by
                  have hm := Nat.choose_mul (n := n) (k := s) (s := t) hts
                  have hpos : 0 < n.choose t := Nat.choose_pos (by omega)
                  have hfac : 0 < t.factorial := Nat.factorial_pos t
                  have h1 := dfac t
                  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h1
                  have h2 : s.choose t * n ^ t ≤ n.choose t * s ^ t := by
                    have : t.factorial * (s.choose t * n ^ t) ≤ t.factorial * (n.choose t * s ^ t) := by
                      calc _ = t.factorial * s.choose t * n ^ t := by ring
                        _ ≤ t.factorial * n.choose t * s ^ t := h1
                        _ = _ := by ring
                    exact Nat.le_of_mul_le_mul_left this hfac
                  apply Nat.le_of_mul_le_mul_left _ hpos
                  calc n.choose t * (n ^ t * (n - t).choose (s - t))
                      = n ^ t * (n.choose t * (n - t).choose (s - t)) := by ring
                    _ = n ^ t * (n.choose s * s.choose t) := by rw [hm]
                    _ = n.choose s * (s.choose t * n ^ t) := by ring
                    _ ≤ n.choose s * (n.choose t * s ^ t) := Nat.mul_le_mul_left _ h2
                    _ = _ := by ring
                set P := (Finset.univ : Finset (Fin n)).powersetCard s with hP
                have hN : P.card = n.choose s := by simp [hP, Finset.card_powersetCard]
                have hNpos : (0:ℝ) < P.card := by rw [hN]; exact_mod_cast Nat.choose_pos hsn
                have hs0 : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
                set m := δ * Real.rpow ((n:ℝ)/s) t with hm
                have hm0 : 0 ≤ m := by
                  rw [hm]; exact mul_nonneg hδ0.le (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hs0.le) _)
                have hmb : m * ((n - t).choose (s - t) : ℝ) ≤ δ * P.card := by
                  rw [hm, show ((t:ℕ):ℝ) = ((t:ℕ):ℝ) from rfl]
                  have : Real.rpow ((n:ℝ)/s) (t:ℝ) = ((n:ℝ)/s)^t := Real.rpow_natCast _ _
                  rw [this, mul_assoc]
                  apply mul_le_mul_of_nonneg_left _ hδ0.le
                  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hs0 t), hN]
                  have := chooseBound
                  have h' : ((n ^ t * (n - t).choose (s - t) : ℕ) : ℝ) ≤ ((s ^ t * n.choose s : ℕ) : ℝ) := by
                    exact_mod_cast this
                  push_cast at h'
                  linarith
                have perP : ∀ p ∈ A.support, (1 - δ) * P.card ≤
                    ∑ S ∈ P, (if m ≤ (queries (hardInstance S t) p : ℝ) then (1:ℝ) else 0) := by
                  intro p hp
                  set Z : ℕ → Finset (Fin n) := fun i => ((trace (fun _ => (0:ℝ)) p).getD i (∅, 0)).1 with hZ
                  have hsub : P.filter (fun S => ¬ m ≤ (queries (hardInstance S t) p : ℝ)) ⊆
                      (Finset.range ⌊m⌋₊).biUnion (fun i => P.filter (fun S => Z i ⊆ S ∧ t ≤ (Z i).card)) := by
                    intro S hS
                    rw [Finset.mem_filter] at hS
                    obtain ⟨i, hi1, hi2, hi3⟩ := key p S (by
                      obtain ⟨q, hq, hq1⟩ := hfind S hS.1 p hp
                      exact ⟨q, List.mem_toFinset.mp hq, hq1⟩)
                    rw [Finset.mem_biUnion]
                    refine ⟨i, ?_, Finset.mem_filter.mpr ⟨hS.1, hi2, hi3⟩⟩
                    rw [Finset.mem_range]
                    have h1 : ((i + 1 : ℕ) : ℝ) ≤ m := by
                      have : ((i+1 : ℕ) : ℝ) ≤ (queries (hardInstance S t) p : ℝ) := by exact_mod_cast hi1
                      push Not at hS
                      linarith [hS.2]
                    have := Nat.le_floor h1
                    omega
                  have hcard : ((P.filter (fun S => ¬ m ≤ (queries (hardInstance S t) p : ℝ))).card : ℝ) ≤
                      ⌊m⌋₊ * ((n - t).choose (s - t) : ℝ) := by
                    have h1 := Finset.card_le_card hsub
                    have h2 := Finset.card_biUnion_le_card_mul (Finset.range ⌊m⌋₊)
                      (fun i => P.filter (fun S => Z i ⊆ S ∧ t ≤ (Z i).card)) ((n - t).choose (s - t))
                      (fun i _ => fiber (Z i))
                    rw [Finset.card_range] at h2
                    exact_mod_cast h1.trans h2
                  have hfl : (⌊m⌋₊ : ℝ) * ((n - t).choose (s - t) : ℝ) ≤ m * ((n - t).choose (s - t) : ℝ) :=
                    mul_le_mul_of_nonneg_right (Nat.floor_le hm0) (Nat.cast_nonneg _)
                  rw [Finset.sum_boole]
                  have hsplit := Finset.card_filter_add_card_filter_not
                    (s := P) (fun S => m ≤ (queries (hardInstance S t) p : ℝ))
                  have hsplit' : ((P.filter (fun S => m ≤ (queries (hardInstance S t) p : ℝ))).card : ℝ) +
                      ((P.filter (fun S => ¬ m ≤ (queries (hardInstance S t) p : ℝ))).card : ℝ) = P.card := by
                    exact_mod_cast hsplit
                  simp only at *
                  linarith
                have hA : Summable (fun p => (A p).toReal) :=
                  ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
                have hA1 : ∑' p, (A p).toReal = 1 := by
                  rw [← ENNReal.tsum_toReal_eq (fun a => PMF.apply_ne_top A a), PMF.tsum_coe]; rfl
                have hS : ∀ S : Finset (Fin n), Summable (fun p => (A p).toReal *
                    (if m ≤ (queries (hardInstance S t) p : ℝ) then (1:ℝ) else 0)) := by
                  intro S
                  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) hA
                  · exact mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
                  · have := (A p).toReal_nonneg
                    split_ifs <;> simp [this]
                rw [← Summable.tsum_finsetSum (fun S _ => hS S), ← tsum_mul_left]
                calc 1 - δ = ∑' p, (A p).toReal * (1 - δ) := by rw [tsum_mul_right, hA1, one_mul]
                  _ ≤ _ := by
                    refine Summable.tsum_le_tsum (fun p => ?_) (hA.mul_right _)
                      ((summable_sum (fun S _ => hS S)).mul_left _)
                    by_cases hp : p ∈ A.support
                    · have h1 := perP p hp
                      rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (P.card : ℝ)), mul_assoc]
                      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
                      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hNpos]
                      exact h1
                    · have : A p = 0 := by simpa [PMF.mem_support_iff] using hp
                      simp [this]
