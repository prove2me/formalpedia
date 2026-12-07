-- Prove2me | solution 1 for RelaxedIndexability.Supplement.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:20:10.853412+00:00
-- url     : https://prove2.me/submissions/1b659cb9-6e87-4e3b-9720-b2247656b6d1

import Mathlib
import Definitions.hex_15.hex_46.Def_RelaxedIndexability_Arm
import Definitions.hex_2d.hex_5b.Def_RelaxedIndexability_Supplement_optimalValue
import Definitions.hex_31.hex_2c.Def_RelaxedIndexability_Supplement_decisionBoundary
import Definitions.hex_e7.hex_80.Def_RelaxedIndexability_Supplement_Indexable

open Matrix

open RelaxedIndexability
open RelaxedIndexability.Supplement

/-- **Theorem 1** (Liu, arXiv:2107.11939v4, Theorem 1, p.15; proof EC.3, pp.ec6–ec8). Consider one
arm and `β ∈ (0, 1)`.

1. (22)–(23) For every belief `ω` in the simplex and every `m₀`, the passive times of the optimal
   single-arm policies from `ω` at subsidy `m₀` have a maximum `D_{β,m₀}(ω)`, and the right
   derivative of `m ↦ V_{β,m}(ω)` at `m₀` exists and equals it.
2. The arm is indexable iff for every `ω` and `m_ω` with `ω ∈ C(m_ω)` the right derivatives `d₀`
   and `d₁` at `m_ω` of `m ↦ V_{β,m}(ω; 0)` and `m ↦ V_{β,m}(ω; 1)` satisfy (24) `d₀ ≥ d₁`, and,
   if `d₀ = d₁`, there is `Δ > 0` with (25) `V_{β,m}(ω; 0) ≥ V_{β,m}(ω; 1)` for all
   `m ∈ (m_ω, m_ω + Δ)`.

**Formalization Note.** A right derivative is `HasDerivWithinAt` on `Set.Ioi`, which asserts
existence and determines the derivative. The interval of (25), printed `(m_ω + ∆m(ω))`, is
`(m_ω, m_ω + ∆m(ω))`, as the proof negates it in (EC.29), p.ec8. -/
theorem solution (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (A : RelaxedIndexability.Arm) :
    (∀ ω ∈ stdSimplex ℝ (Fin A.K), ∀ m₀ : ℝ, ∃ D : ℝ,
      IsGreatest (optimalPassiveTimes β A.P A.B m₀ ω) D ∧
      HasDerivWithinAt (fun m => optimalValue β A.P A.B m ω) D (Set.Ioi m₀) m₀) ∧
    (ArmIndexable β A ↔
      ∀ (ω : Fin A.K → ℝ) (mω : ℝ), ω ∈ decisionBoundary β A.P A.B mω →
        ∃ d₀ d₁ : ℝ,
          HasDerivWithinAt (fun m => optimalActionValue β A.P A.B m false ω) d₀ (Set.Ioi mω) mω ∧
          HasDerivWithinAt (fun m => optimalActionValue β A.P A.B m true ω) d₁ (Set.Ioi mω) mω ∧
          d₁ ≤ d₀ ∧
          (d₀ = d₁ → ∃ Δ : ℝ, 0 < Δ ∧ ∀ m ∈ Set.Ioo mω (mω + Δ),
            optimalActionValue β A.P A.B m true ω ≤ optimalActionValue β A.P A.B m false ω)) := by
              have hPs := A.P_stochastic
              have hrow : ∀ k, A.P k ∈ stdSimplex ℝ (Fin A.K) := fun k =>
                ⟨fun j => hPs.1 k j, sum_row_of_mem_rowStochastic hPs k⟩
              have hvm : ∀ x ∈ stdSimplex ℝ (Fin A.K), x ᵥ* A.P ∈ stdSimplex ℝ (Fin A.K) := by
                intro x hx
                refine ⟨nonneg_vecMul_of_mem_rowStochastic hPs hx.1, ?_⟩
                have h1 : x ⬝ᵥ 1 = 1 := by simpa [dotProduct] using hx.2
                simpa [dotProduct] using vecMul_dotProduct_one_eq_one_rowStochastic hPs h1
              have hsum : ∀ x ∈ stdSimplex ℝ (Fin A.K), ∀ (a b : Fin A.K → ℝ) (c : ℝ),
                  (∀ k, |a k - b k| ≤ c) → |∑ k, x k * a k - ∑ k, x k * b k| ≤ c := by
                intro x hx a b c h
                rw [← Finset.sum_sub_distrib]
                calc |∑ k, (x k * a k - x k * b k)| ≤ ∑ k, |x k * a k - x k * b k| :=
                      Finset.abs_sum_le_sum_abs _ _
                  _ = ∑ k, x k * |a k - b k| := by
                      refine Finset.sum_congr rfl fun k _ => ?_
                      rw [← mul_sub, abs_mul, abs_of_nonneg (hx.1 k)]
                  _ ≤ ∑ k, x k * c := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (hx.1 k)
                  _ = c := by rw [← Finset.sum_mul, hx.2, one_mul]
              have hsumle : ∀ x ∈ stdSimplex ℝ (Fin A.K), ∀ (a : Fin A.K → ℝ) (c : ℝ),
                  (∀ k, a k ≤ c) → ∑ k, x k * a k ≤ c := by
                intro x hx a c h
                calc ∑ k, x k * a k ≤ ∑ k, x k * c :=
                      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (hx.1 k)
                  _ = c := by rw [← Finset.sum_mul, hx.2, one_mul]
              have hgesum : ∀ x ∈ stdSimplex ℝ (Fin A.K), ∀ (a : Fin A.K → ℝ) (c : ℝ),
                  (∀ k, c ≤ a k) → c ≤ ∑ k, x k * a k := by
                intro x hx a c h
                calc c = ∑ k, x k * c := by rw [← Finset.sum_mul, hx.2, one_mul]
                  _ ≤ ∑ k, x k * a k :=
                      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (hx.1 k)
              have hH : ∀ (rA rP : (Fin A.K → ℝ) → ℝ) (n : ℕ) (π : Policy A.K) (x : Fin A.K → ℝ),
                  historyHorizonValue β A.P rA rP (n+1) π x =
                    if π [] then
                      rA x + β * ∑ k, x k * historyHorizonValue β A.P rA rP n (fun h => π (some k :: h)) (A.P k)
                    else
                      rP x + β * historyHorizonValue β A.P rA rP n (fun h => π (none :: h)) (x ᵥ* A.P) :=
                fun _ _ _ _ _ => rfl
              -- geometric Cauchy step
              have L1 : ∀ (rA rP : (Fin A.K → ℝ) → ℝ) (C : ℝ),
                  (∀ y ∈ stdSimplex ℝ (Fin A.K), |rA y| ≤ C ∧ |rP y| ≤ C) →
                  ∀ n (π : Policy A.K) x, x ∈ stdSimplex ℝ (Fin A.K) →
                    dist (historyHorizonValue β A.P rA rP n π x)
                      (historyHorizonValue β A.P rA rP (n+1) π x) ≤ C * β ^ n := by
                intro rA rP C hC n
                induction n with
                | zero =>
                  intro π x hx
                  rw [hH]
                  simp only [historyHorizonValue, mul_zero, Finset.sum_const_zero, add_zero, pow_zero, mul_one,
                    Real.dist_eq, zero_sub, abs_neg]
                  split_ifs
                  · exact (hC x hx).1
                  · exact (hC x hx).2
                | succ n ih =>
                  intro π x hx
                  rw [hH rA rP (n+1) π x, hH rA rP n π x]
                  split_ifs
                  · rw [Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hβ0, pow_succ]
                    have := hsum x hx
                      (fun k => historyHorizonValue β A.P rA rP n (fun h => π (some k :: h)) (A.P k))
                      (fun k => historyHorizonValue β A.P rA rP (n+1) (fun h => π (some k :: h)) (A.P k))
                      (C * β ^ n) (fun k => by
                      rw [← Real.dist_eq]; exact ih _ _ (hrow k))
                    nlinarith
                  · rw [Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hβ0, pow_succ]
                    have := ih (fun h => π (none :: h)) _ (hvm x hx)
                    rw [Real.dist_eq] at this
                    nlinarith
              have L2 : ∀ (rA rP : (Fin A.K → ℝ) → ℝ) (C : ℝ),
                  (∀ y ∈ stdSimplex ℝ (Fin A.K), |rA y| ≤ C ∧ |rP y| ≤ C) →
                  ∀ (π : Policy A.K) x, x ∈ stdSimplex ℝ (Fin A.K) →
                    Filter.Tendsto (fun n => historyHorizonValue β A.P rA rP n π x) Filter.atTop
                      (nhds (historyValue β A.P rA rP π x)) ∧
                    ∀ n, dist (historyHorizonValue β A.P rA rP n π x) (historyValue β A.P rA rP π x)
                      ≤ C * β ^ n / (1 - β) := by
                intro rA rP C hC π x hx
                have hc := cauchySeq_of_le_geometric β C hβ1 (fun n => L1 rA rP C hC n π x hx)
                obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
                have ht : Filter.Tendsto (fun n => historyHorizonValue β A.P rA rP n π x) Filter.atTop
                      (nhds (historyValue β A.P rA rP π x)) := tendsto_nhds_limUnder ⟨a, ha⟩
                exact ⟨ht, dist_le_of_le_geometric_of_tendsto β C hβ1 (fun n => L1 rA rP C hC n π x hx) ht⟩
              have L3 : ∀ (rA rP : (Fin A.K → ℝ) → ℝ) (n : ℕ) x,
                  Continuous (fun π : Policy A.K => historyHorizonValue β A.P rA rP n π x) := by
                intro rA rP n
                induction n with
                | zero => intro x; exact continuous_const
                | succ n ih =>
                  intro x
                  rw [continuous_iff_continuousAt]
                  intro π₀
                  have hU : {π : Policy A.K | π [] = π₀ []} ∈ nhds π₀ :=
                    (continuous_apply ([] : List (Option (Fin A.K)))).continuousAt.preimage_mem_nhds
                      ((isOpen_discrete {π₀ []}).mem_nhds rfl)
                  cases h0 : π₀ [] with
                  | true =>
                    have hc : Continuous (fun π : Policy A.K => rA x + β * ∑ k, x k *
                        historyHorizonValue β A.P rA rP n (fun h => π (some k :: h)) (A.P k)) :=
                      continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun k _ =>
                        continuous_const.mul ((ih (A.P k)).comp (continuous_pi fun h => continuous_apply _))))
                    refine hc.continuousAt.congr (Filter.mem_of_superset hU fun π hπ => ?_)
                    simp only [Set.mem_ofPred_eq] at hπ
                    show _ = historyHorizonValue β A.P rA rP (n+1) π x
                    rw [hH, hπ, h0]; rfl
                  | false =>
                    have hc : Continuous (fun π : Policy A.K => rP x + β *
                        historyHorizonValue β A.P rA rP n (fun h => π (none :: h)) (x ᵥ* A.P)) :=
                      continuous_const.add (continuous_const.mul
                        ((ih _).comp (continuous_pi fun h => continuous_apply _)))
                    refine hc.continuousAt.congr (Filter.mem_of_superset hU fun π hπ => ?_)
                    simp only [Set.mem_ofPred_eq] at hπ
                    show _ = historyHorizonValue β A.P rA rP (n+1) π x
                    rw [hH, hπ, h0]; rfl
              have L4 : ∀ (rA rP : (Fin A.K → ℝ) → ℝ) (C : ℝ),
                  (∀ y ∈ stdSimplex ℝ (Fin A.K), |rA y| ≤ C ∧ |rP y| ≤ C) →
                  ∀ x, x ∈ stdSimplex ℝ (Fin A.K) →
                    Continuous (fun π : Policy A.K => historyValue β A.P rA rP π x) := by
                intro rA rP C hC x hx
                refine TendstoUniformly.continuous (F := fun n π => historyHorizonValue β A.P rA rP n π x) (p := Filter.atTop)
                  ?_ (Filter.Frequently.of_forall fun n => L3 rA rP n x)
                rw [Metric.tendstoUniformly_iff]
                intro ε hε
                have ht : Filter.Tendsto (fun n : ℕ => C * β ^ n / (1 - β)) Filter.atTop (nhds (C * 0 / (1 - β))) :=
                  ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).const_mul C).div_const _
                rw [mul_zero, zero_div] at ht
                filter_upwards [(tendsto_order.1 ht).2 ε hε] with n hn π
                rw [dist_comm]
                exact lt_of_le_of_lt ((L2 rA rP C hC π x hx).2 n) hn
              have hBb : ∀ y ∈ stdSimplex ℝ (Fin A.K), |y ⬝ᵥ A.B| ≤ ∑ i, |A.B i| := by
                intro y hy
                calc |y ⬝ᵥ A.B| = |∑ i, y i * A.B i| := rfl
                  _ ≤ ∑ i, |y i * A.B i| := Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ i, |A.B i| := Finset.sum_le_sum fun i _ => by
                      rw [abs_mul, abs_of_nonneg (hy.1 i)]
                      exact mul_le_of_le_one_left (abs_nonneg _) (mem_Icc_of_mem_stdSimplex hy i).2
              have L5 : ∀ (m : ℝ) n (π : Policy A.K) x,
                  historyHorizonValue β A.P (fun y => y ⬝ᵥ A.B) (fun _ => m) n π x =
                    historyHorizonValue β A.P (fun y => y ⬝ᵥ A.B) (fun _ => 0) n π x +
                      m * historyHorizonValue β A.P (fun _ => 0) (fun _ => 1) n π x := by
                intro m n
                induction n with
                | zero => intro π x; simp [historyHorizonValue]
                | succ n ih =>
                  intro π x
                  rw [hH, hH, hH]
                  split_ifs
                  · simp only [ih]
                    rw [show ∀ (a b : Fin A.K → ℝ), ∑ k, x k * (a k + m * b k) =
                        ∑ k, x k * a k + m * ∑ k, x k * b k from fun a b => by
                          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                          exact Finset.sum_congr rfl fun k _ => by ring]
                    ring
                  · simp only [ih]; ring
              obtain ⟨R, hR⟩ : ∃ R : Policy A.K → (Fin A.K → ℝ) → ℝ,
                  R = fun π x => historyValue β A.P (fun y => y ⬝ᵥ A.B) (fun _ => 0) π x := ⟨_, rfl⟩
              obtain ⟨D, hD⟩ : ∃ D : Policy A.K → (Fin A.K → ℝ) → ℝ,
                  D = fun π x => policyPassiveTime β A.P π x := ⟨_, rfl⟩
              have hCR : ∀ y ∈ stdSimplex ℝ (Fin A.K), |y ⬝ᵥ A.B| ≤ ∑ i, |A.B i| ∧
                  |(fun _ => (0:ℝ)) y| ≤ ∑ i, |A.B i| :=
                fun y hy => ⟨hBb y hy, by simp; exact Finset.sum_nonneg fun i _ => abs_nonneg _⟩
              have hCD : ∀ y ∈ stdSimplex ℝ (Fin A.K), |(fun _ => (0:ℝ)) y| ≤ 1 ∧
                  |(fun _ => (1:ℝ)) y| ≤ 1 := fun y hy => ⟨by simp, by simp⟩
              have hCm : ∀ m : ℝ, ∀ y ∈ stdSimplex ℝ (Fin A.K), |y ⬝ᵥ A.B| ≤ ∑ i, |A.B i| + |m| ∧
                  |(fun _ => m) y| ≤ ∑ i, |A.B i| + |m| :=
                fun m y hy => ⟨by linarith [hBb y hy, abs_nonneg m], by
                  simp; exact Finset.sum_nonneg fun i _ => abs_nonneg _⟩
              have hdec : ∀ (m : ℝ) (π : Policy A.K) x, x ∈ stdSimplex ℝ (Fin A.K) →
                  subsidyValue β A.P A.B m π x = R π x + m * D π x := by
                intro m π x hx
                rw [hR, hD]
                have h1 := (L2 _ _ _ (hCm m) π x hx).1
                have h2 := (L2 _ _ _ hCR π x hx).1
                have h3 := (L2 _ _ _ hCD π x hx).1
                rw [show (fun n => historyHorizonValue β A.P (fun y => y ⬝ᵥ A.B) (fun _ => m) n π x) =
                  fun n => historyHorizonValue β A.P (fun y => y ⬝ᵥ A.B) (fun _ => 0) n π x +
                      m * historyHorizonValue β A.P (fun _ => 0) (fun _ => 1) n π x from
                  funext fun n => L5 m n π x] at h1
                exact tendsto_nhds_unique h1 (h2.add (h3.const_mul m))
              have hRc : ∀ x ∈ stdSimplex ℝ (Fin A.K), Continuous (fun π => R π x) := by
                intro x hx; rw [hR]; exact L4 _ _ _ hCR x hx
              have hDc : ∀ x ∈ stdSimplex ℝ (Fin A.K), Continuous (fun π => D π x) := by
                intro x hx; rw [hD]; exact L4 _ _ _ hCD x hx
              have hc1 : 1 + β * (1 / (1 - β)) = 1 / (1 - β) := by
                have : (1 - β) ≠ 0 := by linarith
                field_simp; ring
              have hcpos : 0 < 1 / (1 - β) := by apply div_pos one_pos; linarith
              have L6 : ∀ n (π : Policy A.K) x, x ∈ stdSimplex ℝ (Fin A.K) →
                  0 ≤ historyHorizonValue β A.P (fun _ => 0) (fun _ => 1) n π x ∧
                  historyHorizonValue β A.P (fun _ => 0) (fun _ => 1) n π x ≤ 1 / (1 - β) := by
                intro n
                induction n with
                | zero => intro π x hx; simp [historyHorizonValue]; linarith
                | succ n ih =>
                  intro π x hx
                  rw [hH]
                  split_ifs
                  · have a1 := hgesum x hx _ 0 (fun k => (ih (fun h => π (some k :: h)) _ (hrow k)).1)
                    have a2 := hsumle x hx _ _ (fun k => (ih (fun h => π (some k :: h)) _ (hrow k)).2)
                    constructor
                    · positivity
                    · nlinarith
                  · have a1 := ih (fun h => π (none :: h)) _ (hvm x hx)
                    constructor
                    · nlinarith
                    · nlinarith
              have hDb : ∀ (π : Policy A.K) x, x ∈ stdSimplex ℝ (Fin A.K) →
                  0 ≤ D π x ∧ D π x ≤ 1 / (1 - β) := by
                intro π x hx
                have ht := (L2 _ _ _ hCD π x hx).1
                rw [hD]
                exact ⟨ge_of_tendsto' ht fun n => (L6 n π x hx).1, le_of_tendsto' ht fun n => (L6 n π x hx).2⟩
              have hDaa : ∀ x ∈ stdSimplex ℝ (Fin A.K), D (fun _ => true) x = 0 := by
                intro x hx
                have h0 : ∀ n x, historyHorizonValue β A.P (fun _ => 0) (fun _ => 1) n (fun _ => true) x = 0 := by
                  intro n
                  induction n with
                  | zero => intro x; rfl
                  | succ n ih => intro x; rw [hH]; simp [ih]
                have ht := (L2 _ _ _ hCD (fun _ => true) x hx).1
                simp only [h0] at ht
                rw [hD]; exact tendsto_nhds_unique ht tendsto_const_nhds
              have hRap : ∀ x ∈ stdSimplex ℝ (Fin A.K), R (fun _ => false) x = 0 := by
                intro x hx
                have h0 : ∀ n x, historyHorizonValue β A.P (fun y => y ⬝ᵥ A.B) (fun _ => 0) n
                    (fun _ => false) x = 0 := by
                  intro n
                  induction n with
                  | zero => intro x; rfl
                  | succ n ih => intro x; rw [hH]; simp [ih]
                have ht := (L2 _ _ _ hCR (fun _ => false) x hx).1
                simp only [h0] at ht
                rw [hR]; exact tendsto_nhds_unique ht tendsto_const_nhds
              have hDap : ∀ x ∈ stdSimplex ℝ (Fin A.K), D (fun _ => false) x = 1 / (1 - β) := by
                intro x hx
                have h0 : ∀ n x, historyHorizonValue β A.P (fun _ => 0) (fun _ => 1) n
                    (fun _ => false) x = (1 - β ^ n) / (1 - β) := by
                  have : (1 - β) ≠ 0 := by linarith
                  intro n
                  induction n with
                  | zero => intro x; simp [historyHorizonValue]
                  | succ n ih => intro x; rw [hH]; simp only [ih]; simp; field_simp; ring
                have ht := (L2 _ _ _ hCD (fun _ => false) x hx).1
                simp only [h0] at ht
                have ht2 : Filter.Tendsto (fun n : ℕ => (1 - β ^ n) / (1 - β)) Filter.atTop
                    (nhds ((1 - 0) / (1 - β))) :=
                  (tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1)).div_const _
                rw [sub_zero] at ht2
                rw [hD]; exact tendsto_nhds_unique ht ht2
              have hmax : ∀ (m : ℝ) x, x ∈ stdSimplex ℝ (Fin A.K) → ∃ πs : Policy A.K,
                  (∀ π, R π x + m * D π x ≤ R πs x + m * D πs x) ∧
                  optimalValue β A.P A.B m x = R πs x + m * D πs x := by
                intro m x hx
                have hg : Continuous (fun π => R π x + m * D π x) :=
                  (hRc x hx).add (continuous_const.mul (hDc x hx))
                obtain ⟨πs, -, hπs⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.continuousOn
                have h1 : ∀ π, R π x + m * D π x ≤ R πs x + m * D πs x := fun π => hπs (Set.mem_univ π)
                refine ⟨πs, h1, ?_⟩
                unfold optimalValue
                simp only [hdec m _ x hx]
                exact le_antisymm (ciSup_le h1) (le_ciSup ⟨_, Set.forall_mem_range.2 h1⟩ πs)
              have part1 : ∀ ω ∈ stdSimplex ℝ (Fin A.K), ∀ m₀ : ℝ, ∃ d : ℝ,
                  IsGreatest (optimalPassiveTimes β A.P A.B m₀ ω) d ∧
                  HasDerivWithinAt (fun m => optimalValue β A.P A.B m ω) d (Set.Ioi m₀) m₀ := by
                intro ω hω m₀
                obtain ⟨π0, hπ0, hV0⟩ := hmax m₀ ω hω
                have hOc : IsClosed {π : Policy A.K | R π ω + m₀ * D π ω = optimalValue β A.P A.B m₀ ω} :=
                  isClosed_eq ((hRc ω hω).add (continuous_const.mul (hDc ω hω))) continuous_const
                obtain ⟨π₁, hπ₁O, hπ₁⟩ := hOc.isCompact.exists_isMaxOn ⟨π0, hV0.symm⟩ (hDc ω hω).continuousOn
                have hπ₁O' : R π₁ ω + m₀ * D π₁ ω = optimalValue β A.P A.B m₀ ω := hπ₁O
                have hgle : ∀ m, ∀ π, R π ω + m * D π ω ≤ optimalValue β A.P A.B m ω := by
                  intro m π
                  obtain ⟨πs, h1, h2⟩ := hmax m ω hω
                  rw [h2]; exact h1 π
                refine ⟨D π₁ ω, ⟨⟨π₁, ?_, ?_⟩, ?_⟩, ?_⟩
                · show subsidyValue β A.P A.B m₀ π₁ ω = optimalValue β A.P A.B m₀ ω
                  rw [hdec m₀ π₁ ω hω]; exact hπ₁O'
                · rw [hD]
                · rintro _ ⟨π, hπ, rfl⟩
                  have hπ' : subsidyValue β A.P A.B m₀ π ω = optimalValue β A.P A.B m₀ ω := hπ
                  rw [hdec m₀ π ω hω] at hπ'
                  have h' : D π ω ≤ D π₁ ω := hπ₁ (show π ∈ {π : Policy A.K | R π ω + m₀ * D π ω =
                    optimalValue β A.P A.B m₀ ω} from hπ')
                  simpa [hD] using h'
                · set d := D π₁ ω with hd
                  set V := fun m => optimalValue β A.P A.B m ω with hVdef
                  have hd0 : 0 ≤ d := (hDb π₁ ω hω).1
                  have hlow : ∀ m, V m₀ + (m - m₀) * d ≤ V m := by
                    intro m
                    have := hgle m π₁
                    simp only [hVdef, ← hπ₁O']
                    linarith
                  have hup : ∀ ε > 0, ∃ δ > 0, ∀ m, m₀ < m → m < m₀ + δ →
                      V m ≤ V m₀ + (m - m₀) * (d + ε) := by
                    intro ε hε
                    have hKc : IsClosed {π : Policy A.K | d + ε ≤ D π ω} :=
                      isClosed_le continuous_const (hDc ω hω)
                    have hout : ∀ m, m₀ < m → ∀ π, D π ω < d + ε →
                        R π ω + m * D π ω ≤ V m₀ + (m - m₀) * (d + ε) := by
                      intro m hm π hπ
                      have := hgle m₀ π
                      simp only [hVdef]
                      nlinarith
                    rcases ({π : Policy A.K | d + ε ≤ D π ω}).eq_empty_or_nonempty with hE | hE
                    · refine ⟨1, one_pos, fun m hm _ => ?_⟩
                      obtain ⟨πs, -, h2⟩ := hmax m ω hω
                      simp only [hVdef] at *
                      rw [h2]
                      refine hout m hm πs (not_le.1 fun h => ?_)
                      have : πs ∈ {π : Policy A.K | d + ε ≤ D π ω} := h
                      rw [hE] at this; exact this
                    · obtain ⟨π₂, hπ₂K, hπ₂⟩ := hKc.isCompact.exists_isMaxOn hE
                        ((hRc ω hω).add (continuous_const.mul (hDc ω hω))).continuousOn
                      have hπ₂K' : d + ε ≤ D π₂ ω := hπ₂K
                      have hlt : R π₂ ω + m₀ * D π₂ ω < V m₀ := by
                        rcases lt_or_eq_of_le (hgle m₀ π₂) with h | h
                        · exact h
                        · have := hπ₁ (show π₂ ∈ {π : Policy A.K | R π ω + m₀ * D π ω =
                            optimalValue β A.P A.B m₀ ω} from h)
                          have : D π₂ ω ≤ d := this
                          linarith
                      refine ⟨(V m₀ - (R π₂ ω + m₀ * D π₂ ω)) * (1 - β),
                        mul_pos (by linarith) (by linarith), fun m hm hm2 => ?_⟩
                      obtain ⟨πs, -, h2⟩ := hmax m ω hω
                      have hV : V m = R πs ω + m * D πs ω := h2
                      rw [hV]
                      by_cases hK : d + ε ≤ D πs ω
                      · have h3 : R πs ω + m₀ * D πs ω ≤ R π₂ ω + m₀ * D π₂ ω := hπ₂ hK
                        have h4 := (hDb πs ω hω).2
                        have h5 : (m - m₀) * D πs ω ≤ (m - m₀) * (1 / (1 - β)) :=
                          mul_le_mul_of_nonneg_left h4 (by linarith)
                        have h6 : (m - m₀) * (1 / (1 - β)) < V m₀ - (R π₂ ω + m₀ * D π₂ ω) := by
                          rw [mul_one_div, div_lt_iff₀ (by linarith)]; linarith
                        nlinarith
                      · exact hout m hm πs (not_le.1 hK)
                  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp), Metric.tendsto_nhdsWithin_nhds]
                  intro ε hε
                  obtain ⟨δ, hδ, hδ'⟩ := hup (ε / 2) (by linarith)
                  refine ⟨δ, hδ, fun {m} hm hdist => ?_⟩
                  have hm' : m₀ < m := hm
                  have hm2 : m < m₀ + δ := by
                    rw [Real.dist_eq, abs_lt] at hdist; linarith
                  have h1 := hlow m
                  have h2 := hδ' m hm' hm2
                  have hpos : 0 < m - m₀ := by linarith
                  rw [slope_def_field, Real.dist_eq, abs_lt]
                  constructor
                  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hpos]; nlinarith
                  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos]; nlinarith
              refine ⟨part1, ?_⟩
              have hgle : ∀ m (π : Policy A.K) y, y ∈ stdSimplex ℝ (Fin A.K) →
                  R π y + m * D π y ≤ optimalValue β A.P A.B m y := by
                intro m π y hy
                obtain ⟨πs, h1, h2⟩ := hmax m y hy
                rw [h2]; exact h1 π
              have hRb : ∀ (π : Policy A.K) y, y ∈ stdSimplex ℝ (Fin A.K) →
                  |R π y| ≤ (∑ i, |A.B i|) / (1 - β) := by
                intro π y hy
                have := (L2 _ _ _ hCR π y hy).2 0
                rw [hR]
                simpa [historyHorizonValue, dist_comm, Real.dist_eq] using this
              have hcc : (1 - β) * (1 / (1 - β)) = 1 := by
                have : (1 - β) ≠ 0 := by linarith
                field_simp
              have hLip : ∀ y ∈ stdSimplex ℝ (Fin A.K), ∀ m m' : ℝ,
                  optimalValue β A.P A.B m y - optimalValue β A.P A.B m' y ≤ |m - m'| * (1 / (1 - β)) := by
                intro y hy m m'
                obtain ⟨π, -, h2⟩ := hmax m y hy
                have h3 := hgle m' π y hy
                have h4 := hDb π y hy
                have h5 : (m - m') * D π y ≤ |m - m'| * D π y :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) h4.1
                have h6 : |m - m'| * D π y ≤ |m - m'| * (1 / (1 - β)) :=
                  mul_le_mul_of_nonneg_left h4.2 (abs_nonneg _)
                rw [h2]; nlinarith
              have hVc : ∀ y ∈ stdSimplex ℝ (Fin A.K), Continuous (fun m => optimalValue β A.P A.B m y) := by
                intro y hy
                refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (1 / (1 - β))) fun m m' => ?_).continuous
                rw [Real.coe_toNNReal _ hcpos.le, Real.dist_eq, Real.dist_eq, abs_le]
                constructor
                · have := hLip y hy m' m
                  rw [abs_sub_comm] at this
                  linarith
                · have := hLip y hy m m'
                  linarith
              have hA0 : ∀ m ω, optimalActionValue β A.P A.B m false ω =
                  m + β * optimalValue β A.P A.B m (ω ᵥ* A.P) := by
                intro m ω; simp [optimalActionValue, RelaxedIndexability.beliefStep]
              have hA1 : ∀ m ω, optimalActionValue β A.P A.B m true ω =
                  ω ⬝ᵥ A.B + β * ∑ k, ω k * optimalValue β A.P A.B m (A.P k) := by
                intro m ω; simp [optimalActionValue, RelaxedIndexability.beliefStep]
              have hder0 : ∀ ω ∈ stdSimplex ℝ (Fin A.K), ∀ mω, ∃ d₀,
                  HasDerivWithinAt (fun m => optimalActionValue β A.P A.B m false ω) d₀ (Set.Ioi mω) mω := by
                intro ω hω mω
                obtain ⟨d, -, hd⟩ := part1 _ (hvm ω hω) mω
                refine ⟨1 + β * d, ?_⟩
                rw [show (fun m => optimalActionValue β A.P A.B m false ω) =
                  fun m => m + β * optimalValue β A.P A.B m (ω ᵥ* A.P) from funext fun m => hA0 m ω]
                exact (hasDerivWithinAt_id mω _).add (hd.const_mul β)
              have hder1 : ∀ ω ∈ stdSimplex ℝ (Fin A.K), ∀ mω, ∃ d₁,
                  HasDerivWithinAt (fun m => optimalActionValue β A.P A.B m true ω) d₁ (Set.Ioi mω) mω := by
                intro ω hω mω
                have : ∀ k, ∃ d, HasDerivWithinAt (fun m => optimalValue β A.P A.B m (A.P k)) d
                    (Set.Ioi mω) mω := fun k => by
                  obtain ⟨d, -, hd⟩ := part1 _ (hrow k) mω
                  exact ⟨d, hd⟩
                choose dk hdk using this
                refine ⟨0 + β * ∑ k, ω k * dk k, ?_⟩
                rw [show (fun m => optimalActionValue β A.P A.B m true ω) =
                  fun m => ω ⬝ᵥ A.B + β * ∑ k, ω k * optimalValue β A.P A.B m (A.P k) from
                    funext fun m => hA1 m ω]
                exact (hasDerivWithinAt_const _ _ _).add
                  ((HasDerivWithinAt.fun_sum fun k _ => (hdk k).const_mul (ω k)).const_mul β)
              have hAc0 : ∀ ω ∈ stdSimplex ℝ (Fin A.K),
                  Continuous (fun m => optimalActionValue β A.P A.B m false ω) := by
                intro ω hω
                simp only [hA0]
                exact continuous_id.add (continuous_const.mul (hVc _ (hvm ω hω)))
              have hAc1 : ∀ ω ∈ stdSimplex ℝ (Fin A.K),
                  Continuous (fun m => optimalActionValue β A.P A.B m true ω) := by
                intro ω hω
                simp only [hA1]
                exact continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun k _ =>
                  continuous_const.mul (hVc _ (hrow k))))
              constructor
              · intro hI ω mω hC
                obtain ⟨hω, hCe⟩ := hC
                obtain ⟨d₀, h0⟩ := hder0 ω hω mω
                obtain ⟨d₁, h1⟩ := hder1 ω hω mω
                have hpas : ∀ m, mω ≤ m →
                    optimalActionValue β A.P A.B m true ω ≤ optimalActionValue β A.P A.B m false ω :=
                  fun m hm => (hI.1 hm ⟨hω, hCe.le⟩).2
                refine ⟨d₀, d₁, h0, h1, ?_, fun _ => ⟨1, one_pos, fun m hm => hpas m hm.1.le⟩⟩
                have hT := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 (h0.sub h1)
                have : 0 ≤ d₀ - d₁ := by
                  refine ge_of_tendsto hT (eventually_nhdsWithin_of_forall fun m hm => ?_)
                  have hm' : mω < m := hm
                  rw [slope_def_field]
                  apply div_nonneg _ (by linarith)
                  have := hpas m hm'.le
                  simp only [Pi.sub_apply]
                  linarith
                linarith
              · intro hcond
                refine ⟨?_, ?_, ?_⟩
                · intro m m' hmm' ω hωP
                  obtain ⟨hω, hle⟩ := hωP
                  refine ⟨hω, ?_⟩
                  by_contra hneg
                  push Not at hneg
                  set g : ℝ → ℝ := fun t => optimalActionValue β A.P A.B t false ω -
                    optimalActionValue β A.P A.B t true ω with hgdef
                  have hg : Continuous g := (hAc0 ω hω).sub (hAc1 ω hω)
                  have hgm : 0 ≤ g m := by simp only [hgdef]; linarith
                  have hgm' : g m' < 0 := by simp only [hgdef]; linarith
                  set T := {t | t ∈ Set.Icc m m' ∧ 0 ≤ g t} with hTdef
                  have hTc : IsClosed T := isClosed_Icc.inter (isClosed_le continuous_const hg)
                  have hTb : BddAbove T := ⟨m', fun t ht => ht.1.2⟩
                  have hsT := hTc.csSup_mem ⟨m, ⟨le_refl m, hmm'⟩, hgm⟩ hTb
                  set s := sSup T with hs
                  have hsm' : s < m' := by
                    rcases lt_or_eq_of_le hsT.1.2 with h | h
                    · exact h
                    · exfalso; have := hsT.2; rw [h] at this; linarith
                  have hneg' : ∀ t, s < t → t ≤ m' → g t < 0 := by
                    intro t hst htm
                    by_contra hc
                    push Not at hc
                    have : t ≤ s := le_csSup hTb ⟨⟨by linarith [hsT.1.1], htm⟩, hc⟩
                    linarith
                  have hev : ∀ᶠ t in nhdsWithin s (Set.Ioi s), g t < 0 := by
                    filter_upwards [Ioo_mem_nhdsGT hsm'] with t ht using hneg' t ht.1 ht.2.le
                  have hgs0 : g s ≤ 0 :=
                    le_of_tendsto (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
                      (hev.mono fun t ht => ht.le)
                  have hgs : g s = 0 := le_antisymm hgs0 hsT.2
                  have hbd : ω ∈ decisionBoundary β A.P A.B s := by
                    refine ⟨hω, ?_⟩
                    simp only [hgdef] at hgs
                    linarith
                  obtain ⟨d₀, d₁, h0, h1, hd, hΔ⟩ := hcond ω s hbd
                  rcases lt_or_eq_of_le hd with hlt | heq
                  · have hT := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 (h0.sub h1)
                    have hev2 : ∀ᶠ t in nhdsWithin s (Set.Ioi s),
                        0 < slope (fun m => optimalActionValue β A.P A.B m false ω -
                          optimalActionValue β A.P A.B m true ω) s t :=
                      hT.eventually (lt_mem_nhds (by linarith))
                    have hev3 : ∀ᶠ t in nhdsWithin s (Set.Ioi s), s < t := self_mem_nhdsWithin
                    obtain ⟨t, ht1, ht2, ht3⟩ := (hev.and (hev2.and hev3)).exists
                    rw [slope_def_field] at ht2
                    have hpos : 0 < t - s := by linarith
                    have := (div_pos_iff_of_pos_right hpos).1 ht2
                    have h' : g t - g s > 0 := this
                    linarith
                  · obtain ⟨Δ, hΔ0, hΔ'⟩ := hΔ heq.symm
                    obtain ⟨t, ht1, ht2⟩ := (hev.and (Ioo_mem_nhdsGT (by linarith : s < s + Δ))).exists
                    have := hΔ' t ht2
                    have : 0 ≤ g t := by simp only [hgdef]; linarith
                    linarith
                · rw [Set.eq_empty_iff_forall_notMem]
                  intro ω hω
                  rw [Set.mem_iInter] at hω
                  have hωS := (hω 0).1
                  obtain ⟨M', hM'⟩ : ∃ M', M' = (∑ i, |A.B i|) / (1 - β) := ⟨_, rfl⟩
                  rw [← hM'] at hRb
                  have hM'0 : 0 ≤ M' := by
                    rw [hM']; exact div_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) (by linarith)
                  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min 0 (-(∑ i, |A.B i|) - 2 * β * M' - 1) := ⟨_, rfl⟩
                  have hm0 : m ≤ 0 := hm ▸ min_le_left _ _
                  have hm1 : m ≤ -(∑ i, |A.B i|) - 2 * β * M' - 1 := hm ▸ min_le_right _ _
                  have hup : ∀ y ∈ stdSimplex ℝ (Fin A.K), optimalValue β A.P A.B m y ≤ M' := by
                    intro y hy; obtain ⟨π, -, h2⟩ := hmax m y hy; rw [h2]
                    have := (abs_le.1 (hRb π y hy)).2; have := (hDb π y hy).1; nlinarith
                  have hlo : ∀ y ∈ stdSimplex ℝ (Fin A.K), -M' ≤ optimalValue β A.P A.B m y := by
                    intro y hy; have := hgle m (fun _ => true) y hy; rw [hDaa y hy] at this
                    have := (abs_le.1 (hRb (fun _ => true) y hy)).1; linarith
                  have h := (hω m).2
                  rw [hA0, hA1] at h
                  have e1 := mul_le_mul_of_nonneg_left (hup _ (hvm ω hωS)) hβ0.le
                  have e2 := mul_le_mul_of_nonneg_left (hgesum ω hωS _ _ (fun k => hlo _ (hrow k))) hβ0.le
                  have e3 := (abs_le.1 (hBb ω hωS)).1
                  nlinarith
                · ext ω
                  constructor
                  · intro h; rw [Set.mem_iUnion] at h; obtain ⟨m, hm⟩ := h; exact hm.1
                  · intro hωS
                    rw [Set.mem_iUnion]
                    obtain ⟨M', hM'⟩ : ∃ M', M' = (∑ i, |A.B i|) / (1 - β) := ⟨_, rfl⟩
                    rw [← hM'] at hRb
                    have hM'0 : 0 ≤ M' := by
                      rw [hM']; exact div_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) (by linarith)
                    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = max 0 ((∑ i, |A.B i|) + β * M') := ⟨_, rfl⟩
                    have hm0 : 0 ≤ m := hm ▸ le_max_left _ _
                    have hm1 : (∑ i, |A.B i|) + β * M' ≤ m := hm ▸ le_max_right _ _
                    refine ⟨m, hωS, ?_⟩
                    rw [hA0, hA1]
                    have hup : ∀ y ∈ stdSimplex ℝ (Fin A.K),
                        optimalValue β A.P A.B m y ≤ M' + m * (1 / (1 - β)) := by
                      intro y hy; obtain ⟨π, -, h2⟩ := hmax m y hy; rw [h2]
                      have := (abs_le.1 (hRb π y hy)).2
                      have := mul_le_mul_of_nonneg_left (hDb π y hy).2 hm0
                      linarith
                    have hlo : m * (1 / (1 - β)) ≤ optimalValue β A.P A.B m (ω ᵥ* A.P) := by
                      have := hgle m (fun _ => false) _ (hvm ω hωS)
                      rw [hRap _ (hvm ω hωS), hDap _ (hvm ω hωS)] at this; linarith
                    have e1 := mul_le_mul_of_nonneg_left hlo hβ0.le
                    have e2 := mul_le_mul_of_nonneg_left (hsumle ω hωS _ _ (fun k => hup _ (hrow k))) hβ0.le
                    have e3 := (abs_le.1 (hBb ω hωS)).2
                    nlinarith
