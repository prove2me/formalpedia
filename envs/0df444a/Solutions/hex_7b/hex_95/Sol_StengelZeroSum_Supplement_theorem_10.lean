-- Prove2me | solution 1 for StengelZeroSum.Supplement.theorem_10
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:30:12.53229+00:00
-- url     : https://prove2.me/submissions/b6cc5fec-2320-4ff5-b874-4f7ba02ddb76

import Mathlib
import Definitions.hex_fc.hex_ed.Def_MatousekLP_Duality_MinimallyInfeasible
import Definitions.hex_5f.hex_1c.Def_StengelZeroSum_Supplement_IsMinimallyInfeasibleEq

open Matrix MatousekLP.Duality

open StengelZeroSum
open StengelZeroSum.Supplement

/-- **Theorem 10 (Conforti, Di Summa, and Zambelli)**, von Stengel, *Zero-Sum Games and Linear Programming Duality*, arXiv:2205.11196v6, Theorem 10, eq. (78), p.26:
"Let `A ∈ ℝ^{m×n}` and `b ∈ ℝ^n` [read: `ℝ^m`] and let `a_1, …, a_m` be the rows of `A`.
Suppose the system `Ax ≤ b` is minimally infeasible. (i) Then the system `Ax = b` is
minimally infeasible. (ii) Reversing any inequality `a_i x ≤ b_i` in `Ax ≤ b` creates a
feasible system: `∀ i ∈ [m] ∃ x^(i) ∈ ℝ^n : a_i x^(i) > b_i, ∀ k ∈ [m] − {i} : a_k x^(i) = b_k`."

**Formalization Note** The printed `b ∈ ℝ^n` is a typo: `b` has one entry `b_i` per row `a_i`,
so `b : Fin m → ℝ`. "`Ax ≤ b` minimally infeasible" is the published
`MatousekLP.Duality.IsMinimallyInfeasible` (the paper's definition, p.26), "`Ax = b` minimally
infeasible" is `IsMinimallyInfeasibleEq`. Rows `[m]` are `Fin m`. `0 < m`, `0 < n` are the
standing assumption (p.4). -/
theorem solution {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (h : IsMinimallyInfeasible A b) :
    IsMinimallyInfeasibleEq A b ∧
      ∀ i : Fin m, ∃ x : Fin n → ℝ, b i < (A *ᵥ x) i ∧ ∀ k : Fin m, k ≠ i → (A *ᵥ x) k = b k := by
        classical
        have farkas : ∀ n : ℕ, ∀ (ι : Type) [Fintype ι] (A : ι → Fin n → ℝ) (b : ι → ℝ),
              (¬ ∃ x : Fin n → ℝ, ∀ i, ∑ j, A i j * x j ≤ b i) →
              ∃ y : ι → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ j, ∑ i, y i * A i j = 0) ∧ ∑ i, y i * b i < 0 := by
          classical
          intro n
          induction n with
          | zero =>
            intro ι _ A b hinf
            push Not at hinf
            obtain ⟨i, hi⟩ := hinf (fun _ => 0)
            simp only [Finset.univ_eq_empty, Finset.sum_empty] at hi
            refine ⟨fun k => if k = i then 1 else 0, fun k => by dsimp only; split_ifs <;> norm_num, fun j => j.elim0, ?_⟩
            simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
            linarith
          | succ n ih =>
            intro ι _ A b hinf
            let M : ι ⊕ (ι × ι) → ι → ℝ := Sum.elim
              (fun i k => if A i 0 = 0 ∧ k = i then 1 else 0)
              (fun pq k => if 0 < A pq.1 0 ∧ A pq.2 0 < 0 then
                (if k = pq.1 then -A pq.2 0 else 0) + (if k = pq.2 then A pq.1 0 else 0) else 0)
            have hM0 : ∀ r k, 0 ≤ M r k := by
              intro r k
              rcases r with i | ⟨p, q⟩
              · simp only [M, Sum.elim_inl]; split_ifs <;> norm_num
              · simp only [M, Sum.elim_inr]
                by_cases hpq : 0 < A p 0 ∧ A q 0 < 0
                · rw [if_pos hpq]
                  have := hpq.1; have := hpq.2
                  split_ifs <;> linarith
                · rw [if_neg hpq]
            have hMcol : ∀ r, ∑ k, M r k * A k 0 = 0 := by
              intro r
              rcases r with i | ⟨p, q⟩
              · simp only [M, Sum.elim_inl]
                by_cases hi : A i 0 = 0
                · simp [hi]
                · simp [hi]
              · simp only [M, Sum.elim_inr]
                by_cases hpq : 0 < A p 0 ∧ A q 0 < 0
                · simp only [hpq, and_self, if_true, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
                    Finset.sum_ite_eq', Finset.mem_univ]
                  ring
                · simp [hpq]
            have swap : ∀ (w : ι ⊕ (ι × ι) → ℝ) (f : ι → ℝ),
                ∑ k, (∑ r, w r * M r k) * f k = ∑ r, w r * ∑ k, M r k * f k := by
              intro w f
              simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
              exact Finset.sum_comm
            let A' : ι ⊕ (ι × ι) → Fin n → ℝ := fun r j => ∑ k, M r k * A k j.succ
            let b' : ι ⊕ (ι × ι) → ℝ := fun r => ∑ k, M r k * b k
            have hfeas : ¬ ∃ x' : Fin n → ℝ, ∀ r, ∑ j, A' r j * x' j ≤ b' r := by
              rintro ⟨x', hx'⟩
              apply hinf
              let c : ι → ℝ := fun k => b k - ∑ j, A k j.succ * x' j
              have key : ∀ r, 0 ≤ ∑ k, M r k * c k := by
                intro r
                have h1 := hx' r
                have h2 : ∑ j, A' r j * x' j = ∑ k, M r k * ∑ j, A k j.succ * x' j := by
                  simp only [A']
                  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
                  exact Finset.sum_comm
                simp only [c, mul_sub, Finset.sum_sub_distrib]
                simp only [b'] at h1
                linarith
              have hz : ∀ i, A i 0 = 0 → 0 ≤ c i := by
                intro i hi
                have := key (Sum.inl i)
                simpa [M, hi] using this
              have hpair : ∀ p q, 0 < A p 0 → A q 0 < 0 → c q / A q 0 ≤ c p / A p 0 := by
                intro p q hp hq
                have := key (Sum.inr (p, q))
                simp only [M, Sum.elim_inr, hp, hq, and_self, if_true, add_mul, ite_mul, zero_mul,
                  Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ] at this
                rw [div_le_iff_of_neg hq, div_mul_eq_mul_div, div_le_iff₀ hp]
                nlinarith
              obtain ⟨t, htN, htP⟩ : ∃ t : ℝ, (∀ q, A q 0 < 0 → c q / A q 0 ≤ t) ∧
                  (∀ p, 0 < A p 0 → t ≤ c p / A p 0) := by
                by_cases hN : (Finset.univ.filter (fun q => A q 0 < 0)).Nonempty
                · refine ⟨(Finset.univ.filter (fun q => A q 0 < 0)).sup' hN (fun q => c q / A q 0),
                    fun q hq => Finset.le_sup' (fun q => c q / A q 0) (by simp [hq]),
                    fun p hp => Finset.sup'_le _ _ (fun q hq => hpair p q hp (by simpa using hq))⟩
                · by_cases hP : (Finset.univ.filter (fun p => 0 < A p 0)).Nonempty
                  · refine ⟨(Finset.univ.filter (fun p => 0 < A p 0)).inf' hP (fun p => c p / A p 0),
                      fun q hq => absurd ⟨q, by simp [hq]⟩ hN,
                      fun p hp => Finset.inf'_le (fun p => c p / A p 0) (by simp [hp])⟩
                  · exact ⟨0, fun q hq => absurd ⟨q, by simp [hq]⟩ hN,
                      fun p hp => absurd ⟨p, by simp [hp]⟩ hP⟩
              refine ⟨(Fin.cons t x' : Fin (n+1) → ℝ), fun i => ?_⟩
              rw [Fin.sum_univ_succ]
              simp only [Fin.cons_zero, Fin.cons_succ]
              have : A i 0 * t ≤ c i := by
                rcases lt_trichotomy (A i 0) 0 with hlt | heq | hgt
                · have := htN i hlt
                  rw [div_le_iff_of_neg hlt] at this
                  linarith
                · rw [heq, zero_mul]; exact hz i heq
                · have := htP i hgt
                  rw [le_div_iff₀ hgt] at this
                  linarith
              simp only [c] at this
              linarith
            obtain ⟨y', hy'0, hy'A, hy'b⟩ := ih (ι ⊕ (ι × ι)) A' b' hfeas
            refine ⟨fun k => ∑ r, y' r * M r k, fun k => Finset.sum_nonneg
              (fun r _ => mul_nonneg (hy'0 r) (hM0 r k)), fun j => ?_, ?_⟩
            · refine Fin.cases ?_ (fun j => ?_) j
              · rw [swap]; simp [hMcol]
              · rw [swap]; exact hy'A j
            · rw [swap]; exact hy'b
        have hmv : ∀ (x : Fin n → ℝ) (k : Fin m), (A *ᵥ x) k = ∑ j, A k j * x j := by
          intro x k; simp [Matrix.mulVec, dotProduct]
        obtain ⟨y, hy0, hyA, hyb⟩ := farkas n (Fin m) (fun i j => A i j) b (by
          rintro ⟨x, hx⟩
          exact h.1 ⟨x, fun i => by rw [hmv]; exact hx i⟩)
        have supp : ∀ w : Fin m → ℝ, (∀ k, 0 ≤ w k) → (∀ j, ∑ k, w k * A k j = 0) →
            ∑ k, w k * b k < 0 → ∀ k, 0 < w k := by
          intro w hw0 hwA hwb i
          by_contra hi
          have hwi : w i = 0 := le_antisymm (not_lt.mp hi) (hw0 i)
          obtain ⟨x, hx⟩ := h.2 i
          have e0 : ∑ k, w k * ∑ j, A k j * x j = 0 := by
            have : ∑ k, w k * ∑ j, A k j * x j = ∑ j, (∑ k, w k * A k j) * x j := by
              simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
              exact Finset.sum_comm
            rw [this]; simp [hwA]
          have e1 : ∑ k, w k * (b k - ∑ j, A k j * x j) = ∑ k, w k * b k := by
            simp [mul_sub, Finset.sum_sub_distrib, e0]
          have e2 : 0 ≤ ∑ k, w k * (b k - ∑ j, A k j * x j) := by
            apply Finset.sum_nonneg
            intro k _
            by_cases hk : k = i
            · subst hk; simp [hwi]
            · exact mul_nonneg (hw0 k) (sub_nonneg.mpr (by rw [← hmv]; exact hx k hk))
          linarith
        have eqsol : ∀ i, ∃ x : Fin n → ℝ, ∀ k, k ≠ i → ∑ j, A k j * x j = b k := by
          intro i
          by_contra hno
          obtain ⟨u, hu0, huA, hub⟩ := farkas n (Fin m ⊕ Fin m)
            (Sum.elim (fun k j => if k = i then 0 else A k j) (fun k j => if k = i then 0 else -A k j))
            (Sum.elim (fun k => if k = i then 0 else b k) (fun k => if k = i then 0 else -b k)) (by
              rintro ⟨x, hx⟩
              apply hno
              refine ⟨x, fun k hk => le_antisymm ?_ ?_⟩
              · have := hx (Sum.inl k)
                simpa [hk] using this
              · have := hx (Sum.inr k)
                simp only [Sum.elim_inr, hk, if_false, neg_mul, Finset.sum_neg_distrib] at this
                linarith)
          let z : Fin m → ℝ := fun k => if k = i then 0 else u (Sum.inl k) - u (Sum.inr k)
          have hzi : z i = 0 := by simp [z]
          have hzA : ∀ j, ∑ k, z k * A k j = 0 := by
            intro j
            have := huA j
            rw [Fintype.sum_sum_type] at this
            simp only [Sum.elim_inl, Sum.elim_inr] at this
            rw [← this, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            by_cases hk : k = i
            · simp [z, hk]
            · simp [z, hk]; ring
          have hzb : ∑ k, z k * b k < 0 := by
            have := hub
            rw [Fintype.sum_sum_type] at this
            simp only [Sum.elim_inl, Sum.elim_inr] at this
            have e : ∑ k, z k * b k = ∑ k, (u (Sum.inl k) * (if k = i then 0 else b k) +
                u (Sum.inr k) * (if k = i then 0 else -b k)) := by
              refine Finset.sum_congr rfl (fun k _ => ?_)
              by_cases hk : k = i
              · simp [z, hk]
              · simp [z, hk]; ring
            rw [e, Finset.sum_add_distrib]; exact this
          by_cases hneg : ∃ k, z k < 0
          · obtain ⟨k1, hk1⟩ := hneg
            obtain ⟨k0, hk0S, hk0min⟩ := (Finset.univ.filter (fun k => z k < 0)).exists_min_image
              (fun k => y k / (-z k)) ⟨k1, by simp [hk1]⟩
            have hzk0 : z k0 < 0 := by simpa using hk0S
            set t := y k0 / (-z k0) with ht_def
            have hy' := supp y hy0 hyA hyb
            have ht : 0 < t := div_pos (hy' k0) (by linarith)
            let w : Fin m → ℝ := fun k => y k + t * z k
            have hw0 : ∀ k, 0 ≤ w k := by
              intro k
              by_cases hk : z k < 0
              · have := hk0min k (by simp [hk])
                rw [le_div_iff₀ (by linarith)] at this
                simp only [w]; linarith
              · push Not at hk
                have := hy0 k
                simp only [w]; nlinarith
            have hwA : ∀ j, ∑ k, w k * A k j = 0 := by
              intro j
              simp only [w, add_mul, Finset.sum_add_distrib, mul_assoc]
              rw [← Finset.mul_sum, hyA j, hzA j]; ring
            have hwb : ∑ k, w k * b k < 0 := by
              simp only [w, add_mul, Finset.sum_add_distrib, mul_assoc]
              rw [← Finset.mul_sum]
              nlinarith
            have := supp w hw0 hwA hwb k0
            have hwk0 : w k0 = 0 := by
              have hne : z k0 ≠ 0 := ne_of_lt hzk0
              simp only [w, ht_def]
              rw [div_mul_eq_mul_div, div_neg, mul_div_assoc, div_self hne]
              ring
            linarith
          · push Not at hneg
            have := supp z hneg hzA hzb i
            linarith
        have ii : ∀ i : Fin m, ∃ x : Fin n → ℝ, b i < (A *ᵥ x) i ∧
            ∀ k : Fin m, k ≠ i → (A *ᵥ x) k = b k := by
          intro i
          obtain ⟨x, hx⟩ := eqsol i
          refine ⟨x, ?_, fun k hk => by rw [hmv]; exact hx k hk⟩
          by_contra hle
          push Not at hle
          apply h.1
          refine ⟨x, fun k => ?_⟩
          by_cases hk : k = i
          · subst hk; exact hle
          · exact le_of_eq (by rw [hmv]; exact hx k hk)
        refine ⟨⟨?_, fun i => ?_⟩, ii⟩
        · rintro ⟨x, hx⟩
          exact h.1 ⟨x, le_of_eq hx⟩
        · obtain ⟨x, _, hx⟩ := ii i
          exact ⟨x, hx⟩
