-- Prove2me | solution 1 for MarkovEntanglementExact.Supplement.atv_entanglement_bound
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:45:03.792012+00:00
-- url     : https://prove2.me/submissions/e42c5a2c-e358-4a26-9f01-94f96e774bd6

import Mathlib
import Definitions.hex_82.hex_7f.Def_markov_entanglement
import Definitions.hex_23.hex_f9.Def_MarkovEntanglementExact_IsOccupancy

open scoped BigOperators
open MarkovEntanglement

namespace MarkovEntanglementExact.Supplement

/-- **Theorem 4** (entanglement measured by agent-wise total variation). Let `P` be a transition
matrix on the joint state-action pairs of two agents, `E_A(P)`, `E_B(P)` its measures of
entanglement with respect to the agent-wise total variation distance (Eq. (5)), `μ` an
occupancy with positive agent marginals and `P^π_A`, `P^π_B` the local transitions of Eq. (2).

1. For every optimal `P_A` of Eq. (5) for agent `A`: `‖P^π_A − P_A‖_TV ≤ E_A(P)`; and for every
   optimal `P_B` for agent `B`: `‖P^π_B − P_B‖_TV ≤ E_B(P)`.
2. For `0 ≤ γ < 1` and local rewards with `|r_A| ≤ r^A_max`, `|r_B| ≤ r^B_max`, at every joint
   pair `|Q_AB − (Q_A ⊗ e + e ⊗ Q_B)| ≤ 4γ(E_A(P) r^A_max + E_B(P) r^B_max)/(1 − γ)²`.

Source: Chen & Peng, Multi-agent Markov Entanglement, arXiv:2506.02385v3, Theorem 4, p.16, with
Eq. (5), p.16.

**Formalization Note.** `E_A`, `E_B` are the published `entanglementA/B`, the right-hand side of
Eq. (5) (minimum over transition matrices `P_A` of the agent-wise TV distance), which the paper
states equals Eq. (4) under the ATV distance; an optimal solution of Eq. (4) "depends solely on
the closest local transition P_A" (p.16). `P` is any transition matrix on `XA × XB`, `μ` need not
be stationary (positivity on agent marginals only), Q-values are Bellman solutions, and the
vector `‖·‖∞` bound is stated at every joint pair. -/
theorem atv_entanglement_bound_p2o_stage3
    {XA XB : Type*} [Fintype XA] [Fintype XB] [DecidableEq XA] [DecidableEq XB]
    (P : Matrix (XA × XB) (XA × XB) ℝ) (hP : IsTransitionMatrix P)
    (μ : XA × XB → ℝ) (hμ : IsOccupancy μ)
    (PπA : Matrix XA XA ℝ) (PπB : Matrix XB XB ℝ)
    (hPπA : IsLocalTransitionA P μ PπA) (hPπB : IsLocalTransitionB P μ PπB) :
    (∀ PA : Matrix XA XA ℝ, IsTransitionMatrix PA → agentTVDistA P PA = entanglementA P →
        tvDist PπA PA ≤ entanglementA P) ∧
    (∀ PB : Matrix XB XB ℝ, IsTransitionMatrix PB → agentTVDistB P PB = entanglementB P →
        tvDist PπB PB ≤ entanglementB P) ∧
    ∀ (γ : ℝ), 0 ≤ γ → γ < 1 →
      ∀ (rA : XA → ℝ) (rB : XB → ℝ) (rAmax rBmax : ℝ),
        (∀ a, |rA a| ≤ rAmax) → (∀ b, |rB b| ≤ rBmax) →
        ∀ (QAB : XA × XB → ℝ) (QA : XA → ℝ) (QB : XB → ℝ),
          IsBellmanQ P (fun p => rA p.1 + rB p.2) γ QAB →
          IsBellmanQ PπA rA γ QA → IsBellmanQ PπB rB γ QB →
          ∀ p : XA × XB, |QAB p - (QA p.1 + QB p.2)| ≤
            4 * γ * (entanglementA P * rAmax + entanglementB P * rBmax) / (1 - γ) ^ 2 := by
              classical
              obtain ⟨hμ0, hμ1, hmA, hmB⟩ := hμ
              obtain ⟨hP0, hP1⟩ := hP
              have hneA : Nonempty XA := by
                by_contra h
                rw [not_nonempty_iff] at h
                simp at hμ1
              have hneB : Nonempty XB := by
                by_contra h
                rw [not_nonempty_iff] at h
                simp at hμ1
              have hrs : ∀ q : XA × XB, ∑ a', ∑ b', P q (a', b') = 1 := by
                intro q
                rw [← hP1 q, Fintype.sum_prod_type]
              have hrs' : ∀ q : XA × XB, ∑ b', ∑ a', P q (a', b') = 1 := by
                intro q
                rw [Finset.sum_comm]; exact hrs q
              have hTA : IsTransitionMatrix PπA := by
                constructor
                · intro a a'
                  have h : 0 ≤ marginalA μ a * PπA a a' := by
                    rw [hPπA a a']
                    exact Finset.sum_nonneg (fun b _ => mul_nonneg (hμ0 _)
                      (Finset.sum_nonneg (fun b' _ => hP0 _ _)))
                  exact (mul_nonneg_iff_of_pos_left (hmA a)).mp h
                · intro a
                  have h : marginalA μ a * ∑ a', PπA a a' = marginalA μ a * 1 := by
                    rw [Finset.mul_sum]
                    simp_rw [hPπA a]
                    rw [Finset.sum_comm]
                    simp_rw [← Finset.mul_sum, hrs]
                    simp [marginalA]
                  exact mul_left_cancel₀ (hmA a).ne' h
              have hTB : IsTransitionMatrix PπB := by
                constructor
                · intro b b'
                  have h : 0 ≤ marginalB μ b * PπB b b' := by
                    rw [hPπB b b']
                    exact Finset.sum_nonneg (fun a _ => mul_nonneg (hμ0 _)
                      (Finset.sum_nonneg (fun a' _ => hP0 _ _)))
                  exact (mul_nonneg_iff_of_pos_left (hmB b)).mp h
                · intro b
                  have h : marginalB μ b * ∑ b', PπB b b' = marginalB μ b * 1 := by
                    rw [Finset.mul_sum]
                    simp_rw [hPπB b]
                    rw [Finset.sum_comm]
                    simp_rw [← Finset.mul_sum, hrs']
                    simp [marginalB]
                  exact mul_left_cancel₀ (hmB b).ne' h
              have hrowA : ∀ PA : Matrix XA XA ℝ, ∀ p : XA × XB,
                  ∑ j, |(∑ b, P p (j, b)) - PA p.1 j| ≤ 2 * agentTVDistA P PA := by
                intro PA p
                have := le_ciSup (Set.finite_range (fun p : XA × XB =>
                  (1/2:ℝ) * ∑ j : XA, |(∑ b : XB, P p (j, b)) - PA p.1 j|)).bddAbove p
                unfold agentTVDistA; linarith
              have hrowB : ∀ PB : Matrix XB XB ℝ, ∀ p : XA × XB,
                  ∑ j, |(∑ a, P p (a, j)) - PB p.2 j| ≤ 2 * agentTVDistB P PB := by
                intro PB p
                have := le_ciSup (Set.finite_range (fun p : XA × XB =>
                  (1/2:ℝ) * ∑ j : XB, |(∑ a : XA, P p (a, j)) - PB p.2 j|)).bddAbove p
                unfold agentTVDistB; linarith
              have keyA : ∀ PA : Matrix XA XA ℝ, ∀ a, ∑ j, |PπA a j - PA a j| ≤ 2 * agentTVDistA P PA := by
                intro PA a
                have h1 : marginalA μ a * ∑ j, |PπA a j - PA a j| ≤ marginalA μ a * (2 * agentTVDistA P PA) := by
                  calc marginalA μ a * ∑ j, |PπA a j - PA a j|
                      = ∑ j, |∑ b, μ (a,b) * ((∑ b', P (a,b) (j,b')) - PA a j)| := by
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl (fun j _ => ?_)
                        rw [← abs_of_pos (hmA a), ← abs_mul]
                        congr 1
                        rw [mul_sub, hPπA a j, marginalA, Finset.sum_mul,
                          ← Finset.sum_sub_distrib]
                        exact Finset.sum_congr rfl (fun _ _ => by ring)
                    _ ≤ ∑ j, ∑ b, μ (a,b) * |(∑ b', P (a,b) (j,b')) - PA a j| := by
                        refine Finset.sum_le_sum (fun j _ => ?_)
                        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
                        refine Finset.sum_congr rfl (fun b _ => ?_)
                        rw [abs_mul, abs_of_nonneg (hμ0 _)]
                    _ = ∑ b, μ (a,b) * ∑ j, |(∑ b', P (a,b) (j,b')) - PA a j| := by
                        rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
                    _ ≤ ∑ b, μ (a,b) * (2 * agentTVDistA P PA) :=
                        Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hrowA PA (a,b)) (hμ0 _))
                    _ = marginalA μ a * (2 * agentTVDistA P PA) := by rw [marginalA, Finset.sum_mul]
                exact le_of_mul_le_mul_left h1 (hmA a)
              have keyB : ∀ PB : Matrix XB XB ℝ, ∀ b, ∑ j, |PπB b j - PB b j| ≤ 2 * agentTVDistB P PB := by
                intro PB b
                have h1 : marginalB μ b * ∑ j, |PπB b j - PB b j| ≤ marginalB μ b * (2 * agentTVDistB P PB) := by
                  calc marginalB μ b * ∑ j, |PπB b j - PB b j|
                      = ∑ j, |∑ a, μ (a,b) * ((∑ a', P (a,b) (a',j)) - PB b j)| := by
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl (fun j _ => ?_)
                        rw [← abs_of_pos (hmB b), ← abs_mul]
                        congr 1
                        rw [mul_sub, hPπB b j, marginalB, Finset.sum_mul,
                          ← Finset.sum_sub_distrib]
                        exact Finset.sum_congr rfl (fun _ _ => by ring)
                    _ ≤ ∑ j, ∑ a, μ (a,b) * |(∑ a', P (a,b) (a',j)) - PB b j| := by
                        refine Finset.sum_le_sum (fun j _ => ?_)
                        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
                        refine Finset.sum_congr rfl (fun a _ => ?_)
                        rw [abs_mul, abs_of_nonneg (hμ0 _)]
                    _ = ∑ a, μ (a,b) * ∑ j, |(∑ a', P (a,b) (a',j)) - PB b j| := by
                        rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
                    _ ≤ ∑ a, μ (a,b) * (2 * agentTVDistB P PB) :=
                        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hrowB PB (a,b)) (hμ0 _))
                    _ = marginalB μ b * (2 * agentTVDistB P PB) := by rw [marginalB, Finset.sum_mul]
                exact le_of_mul_le_mul_left h1 (hmB b)
              refine ⟨fun PA _ hopt => ?_, fun PB _ hopt => ?_, ?_⟩
              · rw [← hopt]; unfold tvDist
                apply ciSup_le; intro a; have := keyA PA a; linarith
              · rw [← hopt]; unfold tvDist
                apply ciSup_le; intro b; have := keyB PB b; linarith
              intro γ hγ0 hγ1 rA rB rAmax rBmax hrA hrB QAB QA QB hQAB hQA hQB p
              have hg : 0 < 1 - γ := by linarith
              have hrA0 : 0 ≤ rAmax := (abs_nonneg _).trans (hrA (Classical.arbitrary XA))
              have hrB0 : 0 ≤ rBmax := (abs_nonneg _).trans (hrB (Classical.arbitrary XB))
              have hQAbd : ∀ a, |QA a| ≤ rAmax / (1 - γ) := by
                obtain ⟨a0, ha0⟩ := Finite.exists_max (fun a => |QA a|)
                have h : |QA a0| ≤ rAmax + γ * |QA a0| := by
                  calc |QA a0| = |rA a0 + γ * ∑ j, PπA a0 j * QA j| := by rw [← hQA a0]
                    _ ≤ |rA a0| + γ * ∑ j, PπA a0 j * |QA a0| := by
                        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
                        rw [abs_mul, abs_of_nonneg hγ0]
                        refine mul_le_mul_of_nonneg_left ?_ hγ0
                        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
                        rw [abs_mul, abs_of_nonneg (hTA.1 _ _)]
                        exact mul_le_mul_of_nonneg_left (ha0 j) (hTA.1 _ _)
                    _ ≤ rAmax + γ * |QA a0| := by
                        rw [← Finset.sum_mul, hTA.2, one_mul]; linarith [hrA a0]
                intro a
                refine (ha0 a).trans ?_
                rw [le_div_iff₀ hg]; nlinarith
              have hQBbd : ∀ b, |QB b| ≤ rBmax / (1 - γ) := by
                obtain ⟨b0, hb0⟩ := Finite.exists_max (fun b => |QB b|)
                have h : |QB b0| ≤ rBmax + γ * |QB b0| := by
                  calc |QB b0| = |rB b0 + γ * ∑ j, PπB b0 j * QB j| := by rw [← hQB b0]
                    _ ≤ |rB b0| + γ * ∑ j, PπB b0 j * |QB b0| := by
                        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
                        rw [abs_mul, abs_of_nonneg hγ0]
                        refine mul_le_mul_of_nonneg_left ?_ hγ0
                        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
                        rw [abs_mul, abs_of_nonneg (hTB.1 _ _)]
                        exact mul_le_mul_of_nonneg_left (hb0 j) (hTB.1 _ _)
                    _ ≤ rBmax + γ * |QB b0| := by
                        rw [← Finset.sum_mul, hTB.2, one_mul]; linarith [hrB b0]
                intro b
                refine (hb0 b).trans ?_
                rw [le_div_iff₀ hg]; nlinarith
              have heA : ∀ PA : Matrix XA XA ℝ, ∀ q : XA × XB,
                  |∑ q', P q q' * QA q'.1 - ∑ j, PπA q.1 j * QA j| ≤
                    4 * agentTVDistA P PA * (rAmax / (1 - γ)) := by
                intro PA q
                have hs : ∑ q', P q q' * QA q'.1 = ∑ j, (∑ b, P q (j, b)) * QA j := by
                  rw [Fintype.sum_prod_type]; simp_rw [Finset.sum_mul]
                rw [hs, ← Finset.sum_sub_distrib]
                calc |∑ j, ((∑ b, P q (j, b)) * QA j - PπA q.1 j * QA j)|
                    ≤ ∑ j, |(∑ b, P q (j, b)) - PπA q.1 j| * (rAmax / (1 - γ)) := by
                      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
                      rw [← sub_mul, abs_mul]
                      exact mul_le_mul_of_nonneg_left (hQAbd j) (abs_nonneg _)
                  _ ≤ (2 * agentTVDistA P PA + 2 * agentTVDistA P PA) * (rAmax / (1 - γ)) := by
                      rw [← Finset.sum_mul]
                      refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hrA0 hg.le)
                      calc ∑ j, |(∑ b, P q (j, b)) - PπA q.1 j|
                          ≤ ∑ j, (|(∑ b, P q (j, b)) - PA q.1 j| + |PπA q.1 j - PA q.1 j|) := by
                            refine Finset.sum_le_sum fun j _ => ?_
                            have := abs_sub_le (∑ b, P q (j, b)) (PA q.1 j) (PπA q.1 j)
                            rw [abs_sub_comm (PA q.1 j)] at this
                            exact this
                        _ = ∑ j, |(∑ b, P q (j, b)) - PA q.1 j| + ∑ j, |PπA q.1 j - PA q.1 j| :=
                            Finset.sum_add_distrib
                        _ ≤ 2 * agentTVDistA P PA + 2 * agentTVDistA P PA :=
                            add_le_add (hrowA PA q) (keyA PA q.1)
                  _ = 4 * agentTVDistA P PA * (rAmax / (1 - γ)) := by ring
              have heB : ∀ PB : Matrix XB XB ℝ, ∀ q : XA × XB,
                  |∑ q', P q q' * QB q'.2 - ∑ j, PπB q.2 j * QB j| ≤
                    4 * agentTVDistB P PB * (rBmax / (1 - γ)) := by
                intro PB q
                have hs : ∑ q', P q q' * QB q'.2 = ∑ j, (∑ a, P q (a, j)) * QB j := by
                  rw [Fintype.sum_prod_type, Finset.sum_comm]; simp_rw [Finset.sum_mul]
                rw [hs, ← Finset.sum_sub_distrib]
                calc |∑ j, ((∑ a, P q (a, j)) * QB j - PπB q.2 j * QB j)|
                    ≤ ∑ j, |(∑ a, P q (a, j)) - PπB q.2 j| * (rBmax / (1 - γ)) := by
                      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
                      rw [← sub_mul, abs_mul]
                      exact mul_le_mul_of_nonneg_left (hQBbd j) (abs_nonneg _)
                  _ ≤ (2 * agentTVDistB P PB + 2 * agentTVDistB P PB) * (rBmax / (1 - γ)) := by
                      rw [← Finset.sum_mul]
                      refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hrB0 hg.le)
                      calc ∑ j, |(∑ a, P q (a, j)) - PπB q.2 j|
                          ≤ ∑ j, (|(∑ a, P q (a, j)) - PB q.2 j| + |PπB q.2 j - PB q.2 j|) := by
                            refine Finset.sum_le_sum fun j _ => ?_
                            have := abs_sub_le (∑ a, P q (a, j)) (PB q.2 j) (PπB q.2 j)
                            rw [abs_sub_comm (PB q.2 j)] at this
                            exact this
                        _ = ∑ j, |(∑ a, P q (a, j)) - PB q.2 j| + ∑ j, |PπB q.2 j - PB q.2 j| :=
                            Finset.sum_add_distrib
                        _ ≤ 2 * agentTVDistB P PB + 2 * agentTVDistB P PB :=
                            add_le_add (hrowB PB q) (keyB PB q.2)
                  _ = 4 * agentTVDistB P PB * (rBmax / (1 - γ)) := by ring
              have hDrec : ∀ q : XA × XB, QAB q - (QA q.1 + QB q.2) =
                  γ * ∑ q', P q q' * (QAB q' - (QA q'.1 + QB q'.2)) +
                  γ * ((∑ q', P q q' * QA q'.1 - ∑ j, PπA q.1 j * QA j) +
                    (∑ q', P q q' * QB q'.2 - ∑ k, PπB q.2 k * QB k)) := by
                intro q
                rw [hQAB q, hQA q.1, hQB q.2]
                simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
                ring
              have hmain : ∀ PA : Matrix XA XA ℝ, ∀ PB : Matrix XB XB ℝ,
                  |QAB p - (QA p.1 + QB p.2)| ≤
                    4 * γ * (agentTVDistA P PA * rAmax + agentTVDistB P PB * rBmax) / (1 - γ) ^ 2 := by
                intro PA PB
                obtain ⟨q0, hq0⟩ := Finite.exists_max (fun q : XA × XB => |QAB q - (QA q.1 + QB q.2)|)
                have hE := abs_add_le (∑ q', P q0 q' * QA q'.1 - ∑ j, PπA q0.1 j * QA j)
                  (∑ q', P q0 q' * QB q'.2 - ∑ k, PπB q0.2 k * QB k)
                have hEA := heA PA q0
                have hEB := heB PB q0
                have h : |QAB q0 - (QA q0.1 + QB q0.2)| ≤ γ * |QAB q0 - (QA q0.1 + QB q0.2)| +
                    γ * (4 * agentTVDistA P PA * (rAmax / (1 - γ)) +
                      4 * agentTVDistB P PB * (rBmax / (1 - γ))) := by
                  refine (congrArg abs (hDrec q0)).trans_le ?_
                  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
                  · rw [abs_mul, abs_of_nonneg hγ0]
                    refine mul_le_mul_of_nonneg_left ?_ hγ0
                    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                    calc ∑ q', |P q0 q' * (QAB q' - (QA q'.1 + QB q'.2))|
                        ≤ ∑ q', P q0 q' * |QAB q0 - (QA q0.1 + QB q0.2)| := by
                          refine Finset.sum_le_sum fun q' _ => ?_
                          rw [abs_mul, abs_of_nonneg (hP0 _ _)]
                          exact mul_le_mul_of_nonneg_left (hq0 q') (hP0 _ _)
                      _ = |QAB q0 - (QA q0.1 + QB q0.2)| := by
                          rw [← Finset.sum_mul, hP1, one_mul]
                  · rw [abs_mul, abs_of_nonneg hγ0]
                    exact mul_le_mul_of_nonneg_left (hE.trans (add_le_add hEA hEB)) hγ0
                have h2 : |QAB q0 - (QA q0.1 + QB q0.2)| * (1 - γ) ≤
                    γ * (4 * agentTVDistA P PA * (rAmax / (1 - γ)) +
                      4 * agentTVDistB P PB * (rBmax / (1 - γ))) := by nlinarith
                calc |QAB p - (QA p.1 + QB p.2)| ≤ |QAB q0 - (QA q0.1 + QB q0.2)| := hq0 p
                  _ ≤ γ * (4 * agentTVDistA P PA * (rAmax / (1 - γ)) +
                      4 * agentTVDistB P PB * (rBmax / (1 - γ))) / (1 - γ) := by
                      rw [le_div_iff₀ hg]; exact h2
                  _ = 4 * γ * (agentTVDistA P PA * rAmax + agentTVDistB P PB * rBmax) / (1 - γ) ^ 2 := by
                      field_simp
              have : Nonempty {M : Matrix XA XA ℝ // IsTransitionMatrix M} := ⟨⟨PπA, hTA⟩⟩
              have : Nonempty {M : Matrix XB XB ℝ // IsTransitionMatrix M} := ⟨⟨PπB, hTB⟩⟩
              have hc : 0 ≤ 4 * γ / (1 - γ) ^ 2 := by positivity
              have hexp : ∀ x y : ℝ, 4 * γ * (x * rAmax + y * rBmax) / (1 - γ) ^ 2 =
                  4 * γ / (1 - γ) ^ 2 * rAmax * x + 4 * γ / (1 - γ) ^ 2 * rBmax * y := by
                intro x y; ring
              have hA' : ∀ PB : {M : Matrix XB XB ℝ // IsTransitionMatrix M},
                  |QAB p - (QA p.1 + QB p.2)| - 4 * γ / (1 - γ) ^ 2 * rBmax * agentTVDistB P PB.1 ≤
                    4 * γ / (1 - γ) ^ 2 * rAmax * entanglementA P := by
                intro PB
                unfold entanglementA
                rw [Real.mul_iInf_of_nonneg (mul_nonneg hc hrA0)]
                apply le_ciInf
                intro PA
                have := hmain PA.1 PB.1
                rw [hexp] at this
                linarith
              have hB' : |QAB p - (QA p.1 + QB p.2)| - 4 * γ / (1 - γ) ^ 2 * rAmax * entanglementA P ≤
                    4 * γ / (1 - γ) ^ 2 * rBmax * entanglementB P := by
                unfold entanglementB
                rw [Real.mul_iInf_of_nonneg (mul_nonneg hc hrB0)]
                apply le_ciInf
                intro PB
                have := hA' PB
                linarith
              rw [hexp]
              linarith

end MarkovEntanglementExact.Supplement

theorem solution : type_of% @MarkovEntanglementExact.Supplement.atv_entanglement_bound_p2o_stage3 := @MarkovEntanglementExact.Supplement.atv_entanglement_bound_p2o_stage3
