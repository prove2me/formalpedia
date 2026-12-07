-- Prove2me | solution 1 for MarkovEntanglementExact.Supplement.atv_entanglement_bound_multi
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:45:32.429056+00:00
-- url     : https://prove2.me/submissions/6015b6ea-7d64-4d68-80c5-6dcc37bcbe89

import Mathlib
import Definitions.hex_82.hex_7f.Def_markov_entanglement
import Definitions.hex_41.hex_64.Def_markov_entanglement_multi
import Definitions.hex_69.hex_23.Def_markov_entanglement_multi_atv
import Definitions.hex_9e.hex_cd.Def_MarkovEntanglementExact_Supplement_IsOccupancyN

open scoped BigOperators
open MarkovEntanglement

open MarkovEntanglementExact
open MarkovEntanglementExact.Supplement

/-- **Theorem 8** (`N` agents, agent-wise total variation). Let `P` be a transition matrix on the
joint state-action pairs of `N` agents, `μ` an occupancy whose agent marginals are positive,
`P^π_i` the local transition of agent `i` (Appendix H), and `E_i(P)` the measure of Eq. (8) under
the agent-wise total variation distance.

1. For every agent `i` and every optimal `P_i`: `‖P^π_i − P_i‖_∞ ≤ 2E_i(P)`, where `‖·‖_∞` is the
   induced matrix norm (maximum absolute row sum).
2. For `0 ≤ γ < 1` and local rewards with `|r_i| ≤ r^i_max`, at every joint pair
   `|Q(s, a) − Σ_i Q_i(s_i, a_i)| ≤ 4γ(Σ_i E_i(P) r^i_max)/(1 − γ)²`.

Source: Chen & Peng, Multi-agent Markov Entanglement, arXiv:2506.02385v3, Theorem 8, p.40, with
Definition 14 and the local transition of Appendix H, p.40, Eq. (8), p.21, and Definition 5,
p.15.

**Formalization Note.** The printed bound `2_iE(P^π_{1:N})` is read as `2E_i(P^π_{1:N})`
(misplaced subscript), and Appendix H's `ρ^π_{1:N}` as the occupancy `μ`. `E_i` is the published
`agentEntanglementWith i (agentTVDistN i)` (minimum over local transition matrices `P_i` of the
agent-wise TV distance, the `N`-agent form of Eq. (5)). `‖P^π_i − P_i‖_∞ ≤ c` is stated row by
row. `P` is any transition matrix on `Joint S`, `μ` need not be stationary, Q-values are Bellman
solutions, and the vector `‖·‖∞` bound is stated at every joint pair. -/
theorem solution
    {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (P : Matrix (Joint S) (Joint S) ℝ) (hP : IsTransitionMatrix P)
    (μ : Joint S → ℝ) (hμ : IsOccupancyN μ)
    (Pπ : ∀ i, Matrix (S i) (S i) ℝ) (hPπ : ∀ i, IsLocalTransitionN i P μ (Pπ i)) :
    (∀ (i : Fin N) (Popt : Matrix (S i) (S i) ℝ), IsTransitionMatrix Popt →
        agentTVDistN i P Popt = agentEntanglementWith i (agentTVDistN i) P →
        ∀ s : S i, ∑ t, |Pπ i s t - Popt s t| ≤
          2 * agentEntanglementWith i (agentTVDistN i) P) ∧
    ∀ (γ : ℝ), 0 ≤ γ → γ < 1 →
      ∀ (r : ∀ i, S i → ℝ) (rmax : Fin N → ℝ), (∀ i s, |r i s| ≤ rmax i) →
        ∀ (Q : Joint S → ℝ) (Qloc : ∀ i, S i → ℝ),
          IsBellmanQ P (fun p => ∑ i, r i (p i)) γ Q →
          (∀ i, IsBellmanQ (Pπ i) (r i) γ (Qloc i)) →
          ∀ p : Joint S, |Q p - ∑ i, Qloc i (p i)| ≤
            4 * γ * (∑ i, agentEntanglementWith i (agentTVDistN i) P * rmax i) /
              (1 - γ) ^ 2 := by
                obtain ⟨hμnn, hμsum, hμpos⟩ := hμ
                obtain ⟨hPnn, hPsum⟩ := hP
                have hite : ∀ (i : Fin N) (s : S i) (p : Joint S), 0 ≤ (if p i = s then μ p else 0) := by
                  intro i s p; split_ifs
                  · exact hμnn p
                  · exact le_rfl
                have hmarg_nn : ∀ (i : Fin N) (p : Joint S) (t : S i), 0 ≤ marginalN i P p t := by
                  intro i p t; unfold marginalN; apply Finset.sum_nonneg; intro q _
                  split_ifs
                  · exact hPnn _ _
                  · exact le_rfl
                have hmargQ : ∀ (i : Fin N) (p : Joint S) (f : S i → ℝ),
                    ∑ q, P p q * f (q i) = ∑ t, marginalN i P p t * f t := by
                  intro i p f; unfold marginalN; simp only [Finset.sum_mul]; rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl; intro q _; simp [ite_mul]
                have hmarg_sum : ∀ (i : Fin N) (p : Joint S), ∑ t, marginalN i P p t = 1 := by
                  intro i p; have := hmargQ i p (fun _ => 1); simp only [mul_one] at this; rw [← this, hPsum]
                have hPπnn : ∀ i s t, 0 ≤ Pπ i s t := by
                  intro i s t
                  have hm := hμpos i s
                  have : 0 ≤ marginalDist i μ s * Pπ i s t := by
                    rw [hPπ i s t]; apply Finset.sum_nonneg; intro p _
                    exact mul_nonneg (hite i s p) (hmarg_nn i p t)
                  exact (mul_nonneg_iff_of_pos_left hm).mp this
                have hPπsum : ∀ i s, ∑ t, Pπ i s t = 1 := by
                  intro i s
                  have hm := hμpos i s
                  have : marginalDist i μ s * ∑ t, Pπ i s t = marginalDist i μ s * 1 := by
                    rw [Finset.mul_sum, mul_one]
                    simp_rw [hPπ i s]
                    rw [Finset.sum_comm]
                    simp_rw [← Finset.mul_sum, hmarg_sum, mul_one]
                    rfl
                  exact mul_left_cancel₀ hm.ne' this
                have hsup : ∀ (i : Fin N) (Popt : Matrix (S i) (S i) ℝ) (p : Joint S),
                    ∑ t, |marginalN i P p t - Popt (p i) t| ≤ 2 * agentTVDistN i P Popt := by
                  intro i Popt p
                  have : (1/2:ℝ) * ∑ t : S i, |marginalN i P p t - Popt (p i) t| ≤ agentTVDistN i P Popt :=
                    le_ciSup (f := fun p : Joint S => (1/2:ℝ) * ∑ t : S i, |marginalN i P p t - Popt (p i) t|)
                      (Finite.bddAbove_range _) p
                  linarith
                have key1 : ∀ (i : Fin N) (Popt : Matrix (S i) (S i) ℝ) (s : S i),
                    ∑ t, |Pπ i s t - Popt s t| ≤ 2 * agentTVDistN i P Popt := by
                  intro i Popt s
                  have hm := hμpos i s
                  refine le_of_mul_le_mul_left ?_ hm
                  calc marginalDist i μ s * ∑ t, |Pπ i s t - Popt s t|
                      = ∑ t, |∑ p : Joint S, (if p i = s then μ p else 0) * (marginalN i P p t - Popt s t)| := by
                        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
                        have : marginalDist i μ s * |Pπ i s t - Popt s t|
                            = |marginalDist i μ s * Pπ i s t - marginalDist i μ s * Popt s t| := by
                          rw [← mul_sub, abs_mul, abs_of_pos hm]
                        rw [this, hPπ i s t]
                        simp only [marginalDist, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
                    _ ≤ ∑ t, ∑ p : Joint S, (if p i = s then μ p else 0) * |marginalN i P p t - Popt s t| := by
                        apply Finset.sum_le_sum; intro t _
                        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
                        apply Finset.sum_congr rfl; intro p _; rw [abs_mul, abs_of_nonneg (hite i s p)]
                    _ = ∑ p : Joint S, (if p i = s then μ p else 0) * ∑ t, |marginalN i P p t - Popt s t| := by
                        rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
                    _ ≤ ∑ p : Joint S, (if p i = s then μ p else 0) * (2 * agentTVDistN i P Popt) := by
                        apply Finset.sum_le_sum; intro p _
                        by_cases hp : p i = s
                        · rw [if_pos hp]; apply mul_le_mul_of_nonneg_left _ (hμnn p)
                          have := hsup i Popt p; rw [hp] at this; exact this
                        · simp [hp]
                    _ = marginalDist i μ s * (2 * agentTVDistN i P Popt) := by rw [← Finset.sum_mul]; rfl
                refine ⟨fun i Popt _ hopt s => ?_, ?_⟩
                · rw [← hopt]; exact key1 i Popt s
                intro γ hγ0 hγ1 r rmax hr Q Qloc hQ hQl p
                have h1γ : 0 < 1 - γ := by linarith
                have hQlb : ∀ i s, |Qloc i s| ≤ rmax i / (1 - γ) := by
                  intro i s
                  obtain ⟨s0, -, hs0⟩ := Finset.exists_max_image Finset.univ (fun s => |Qloc i s|)
                    ⟨s, Finset.mem_univ _⟩
                  have h : |Qloc i s0| ≤ rmax i + γ * |Qloc i s0| := by
                    calc |Qloc i s0| = |r i s0 + γ * ∑ t, Pπ i s0 t * Qloc i t| := by rw [← hQl i s0]
                      _ ≤ |r i s0| + γ * ∑ t, Pπ i s0 t * |Qloc i t| := by
                          refine (abs_add_le _ _).trans ?_
                          rw [abs_mul, abs_of_nonneg hγ0]
                          gcongr
                          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
                          apply Finset.sum_congr rfl; intro t _
                          rw [abs_mul, abs_of_nonneg (hPπnn i s0 t)]
                      _ ≤ rmax i + γ * ∑ t, Pπ i s0 t * |Qloc i s0| := by
                          gcongr ?_ + γ * ?_
                          · exact hr i s0
                          · apply Finset.sum_le_sum; intro t _
                            exact mul_le_mul_of_nonneg_left (hs0 t (Finset.mem_univ _)) (hPπnn i s0 t)
                      _ = rmax i + γ * |Qloc i s0| := by rw [← Finset.sum_mul, hPπsum, one_mul]
                  rw [le_div_iff₀ h1γ]
                  have := hs0 s (Finset.mem_univ _)
                  nlinarith
                have hrmax : ∀ i, 0 ≤ rmax i := fun i => (abs_nonneg _).trans (hr i (p i))
                have main : ∀ Popt : ∀ i, Matrix (S i) (S i) ℝ, |Q p - ∑ i, Qloc i (p i)| ≤
                    4 * γ * (∑ i, agentTVDistN i P (Popt i) * rmax i) / (1 - γ) ^ 2 := by
                  intro Popt
                  have h4 : ∀ i (q : Joint S), ∑ t, |marginalN i P q t - Pπ i (q i) t|
                      ≤ 4 * agentTVDistN i P (Popt i) := by
                    intro i q
                    calc ∑ t, |marginalN i P q t - Pπ i (q i) t|
                        ≤ ∑ t, (|marginalN i P q t - Popt i (q i) t| + |Pπ i (q i) t - Popt i (q i) t|) := by
                          apply Finset.sum_le_sum; intro t _
                          have := abs_sub_le (marginalN i P q t) (Popt i (q i) t) (Pπ i (q i) t)
                          rw [abs_sub_comm (Popt i (q i) t)] at this; exact this
                      _ = ∑ t, |marginalN i P q t - Popt i (q i) t| + ∑ t, |Pπ i (q i) t - Popt i (q i) t| :=
                          Finset.sum_add_distrib
                      _ ≤ 2 * agentTVDistN i P (Popt i) + 2 * agentTVDistN i P (Popt i) :=
                          add_le_add (hsup i (Popt i) q) (key1 i (Popt i) (q i))
                      _ = 4 * agentTVDistN i P (Popt i) := by ring
                  have hterm : ∀ i (q : Joint S), |∑ t, (marginalN i P q t - Pπ i (q i) t) * Qloc i t|
                      ≤ 4 * agentTVDistN i P (Popt i) * (rmax i / (1 - γ)) := by
                    intro i q
                    have hr0 : 0 ≤ rmax i / (1 - γ) := div_nonneg (hrmax i) h1γ.le
                    calc _ ≤ ∑ t, |marginalN i P q t - Pπ i (q i) t| * (rmax i / (1 - γ)) := by
                          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                          apply Finset.sum_le_sum; intro t _
                          rw [abs_mul]; gcongr; exact hQlb i t
                      _ = (∑ t, |marginalN i P q t - Pπ i (q i) t|) * (rmax i / (1 - γ)) := by
                          rw [Finset.sum_mul]
                      _ ≤ _ := by gcongr; exact h4 i q
                  obtain ⟨D, hD⟩ : ∃ D : Joint S → ℝ, ∀ q, D q = Q q - ∑ i, Qloc i (q i) := ⟨_, fun _ => rfl⟩
                  have hDrec : ∀ q, D q = γ * ∑ q', P q q' * D q' +
                      γ * ∑ i, ∑ t, (marginalN i P q t - Pπ i (q i) t) * Qloc i t := by
                    intro q
                    have e1 : ∑ q', P q q' * Q q' = ∑ q', P q q' * D q' +
                        ∑ i, ∑ t, marginalN i P q t * Qloc i t := by
                      have : ∀ q', P q q' * Q q' = P q q' * D q' + ∑ i, P q q' * Qloc i (q' i) := by
                        intro q'; rw [hD q', ← Finset.mul_sum]; ring
                      simp_rw [this]
                      rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun q' i => P q q' * Qloc i (q' i))]
                      congr 1
                      apply Finset.sum_congr rfl; intro i _; exact hmargQ i q (Qloc i)
                    have e2 : ∑ i, Qloc i (q i) = ∑ i, r i (q i) + γ * ∑ i, ∑ t, Pπ i (q i) t * Qloc i t := by
                      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                      exact Finset.sum_congr rfl (fun i _ => hQl i (q i))
                    rw [hD q, hQ q, e1, e2]
                    simp only [sub_mul, Finset.sum_sub_distrib]
                    ring
                  obtain ⟨q0, -, hq0⟩ := Finset.exists_max_image Finset.univ (fun q => |D q|)
                    ⟨p, Finset.mem_univ _⟩
                  have hb : |D q0| ≤ γ * |D q0| +
                      γ * ∑ i, 4 * agentTVDistN i P (Popt i) * (rmax i / (1 - γ)) := by
                    calc |D q0| = |γ * ∑ q', P q0 q' * D q' +
                          γ * ∑ i, ∑ t, (marginalN i P q0 t - Pπ i (q0 i) t) * Qloc i t| := by rw [← hDrec]
                      _ ≤ γ * ∑ q', P q0 q' * |D q'| +
                          γ * ∑ i, |∑ t, (marginalN i P q0 t - Pπ i (q0 i) t) * Qloc i t| := by
                          refine (abs_add_le _ _).trans ?_
                          rw [abs_mul, abs_mul, abs_of_nonneg hγ0]
                          gcongr
                          · refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
                            apply Finset.sum_congr rfl; intro q' _
                            rw [abs_mul, abs_of_nonneg (hPnn _ _)]
                          · exact Finset.abs_sum_le_sum_abs _ _
                      _ ≤ γ * ∑ q', P q0 q' * |D q0| +
                          γ * ∑ i, 4 * agentTVDistN i P (Popt i) * (rmax i / (1 - γ)) := by
                          gcongr γ * ?_ + γ * ?_
                          · apply Finset.sum_le_sum; intro q' _
                            exact mul_le_mul_of_nonneg_left (hq0 q' (Finset.mem_univ _)) (hPnn _ _)
                          · apply Finset.sum_le_sum; intro i _
                            exact hterm i q0
                      _ = _ := by rw [← Finset.sum_mul, hPsum, one_mul]
                  have hC : (∑ i, 4 * agentTVDistN i P (Popt i) * (rmax i / (1 - γ))) * (1 - γ)
                      = 4 * ∑ i, agentTVDistN i P (Popt i) * rmax i := by
                    rw [Finset.sum_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
                    field_simp
                  rw [← hD p, le_div_iff₀ (by positivity)]
                  have hp0 := hq0 p (Finset.mem_univ _)
                  have h1 : |D q0| * (1 - γ) ≤ γ * ∑ i, 4 * agentTVDistN i P (Popt i) * (rmax i / (1 - γ)) := by
                    nlinarith
                  calc |D p| * (1 - γ) ^ 2 ≤ |D q0| * (1 - γ) * (1 - γ) := by
                        rw [sq, ← mul_assoc]; gcongr
                    _ ≤ γ * (∑ i, 4 * agentTVDistN i P (Popt i) * (rmax i / (1 - γ))) * (1 - γ) := by
                        gcongr
                    _ = 4 * γ * ∑ i, agentTVDistN i P (Popt i) * rmax i := by
                        rw [mul_assoc, hC]; ring
                have hne : ∀ i, ({x : ℝ | ∃ Pi : Matrix (S i) (S i) ℝ, IsTransitionMatrix Pi ∧
                    x = agentTVDistN i P Pi}).Nonempty := by
                  intro i
                  refine ⟨_, 1, ⟨?_, ?_⟩, rfl⟩
                  · intro a b; rw [Matrix.one_apply]; split_ifs <;> norm_num
                  · intro a; simp [Matrix.one_apply]
                have hK : 0 ≤ 4 * γ * (∑ i, rmax i) / (1 - γ) ^ 2 := by
                  have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hrmax i)
                  positivity
                apply le_of_forall_pos_le_add
                intro ε hε
                have hδ : 0 < ε / (4 * γ * (∑ i, rmax i) / (1 - γ) ^ 2 + 1) := by positivity
                have hex : ∀ i, ∃ Pi : Matrix (S i) (S i) ℝ, agentTVDistN i P Pi <
                    agentEntanglementWith i (agentTVDistN i) P + ε / (4 * γ * (∑ i, rmax i) / (1 - γ) ^ 2 + 1) := by
                  intro i
                  obtain ⟨x, ⟨Pi, _, rfl⟩, hx⟩ := Real.lt_sInf_add_pos (hne i) hδ
                  exact ⟨Pi, hx⟩
                choose Popt hPopt using hex
                set δ := ε / (4 * γ * (∑ i, rmax i) / (1 - γ) ^ 2 + 1) with hδdef
                set K := 4 * γ * (∑ i, rmax i) / (1 - γ) ^ 2 with hKdef
                calc |Q p - ∑ i, Qloc i (p i)|
                    ≤ 4 * γ * (∑ i, agentTVDistN i P (Popt i) * rmax i) / (1 - γ) ^ 2 := main Popt
                  _ ≤ 4 * γ * (∑ i, (agentEntanglementWith i (agentTVDistN i) P + δ) * rmax i) / (1 - γ) ^ 2 := by
                      gcongr with i _
                      · exact hrmax i
                      · exact (hPopt i).le
                  _ = 4 * γ * (∑ i, agentEntanglementWith i (agentTVDistN i) P * rmax i) / (1 - γ) ^ 2
                        + δ * K := by
                      rw [hKdef]; simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
                  _ ≤ _ := by
                      have : δ * K ≤ ε := by
                        rw [hδdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
                      linarith
