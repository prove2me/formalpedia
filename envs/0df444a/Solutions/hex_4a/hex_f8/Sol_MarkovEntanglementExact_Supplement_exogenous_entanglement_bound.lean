-- Prove2me | solution 1 for MarkovEntanglementExact.Supplement.exogenous_entanglement_bound
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:45:41.422396+00:00
-- url     : https://prove2.me/submissions/cbc28338-3576-437c-b091-b07df99dca53

import Mathlib
import Definitions.hex_82.hex_7f.Def_markov_entanglement
import Definitions.hex_41.hex_64.Def_markov_entanglement_multi
import Definitions.hex_a9.hex_a4.Def_MarkovEntanglementExact_Supplement_IsOccupancyZ
import Definitions.hex_f3.hex_42.Def_MarkovEntanglementExact_Supplement_IsLocalTransitionZ
import Definitions.hex_49.hex_62.Def_MarkovEntanglementExact_Supplement_exoATVDist
import Definitions.hex_af.hex_a7.Def_MarkovEntanglementExact_Supplement_exoEntanglement

open scoped BigOperators
open MarkovEntanglement

open MarkovEntanglementExact
open MarkovEntanglementExact.Supplement

/-- **Theorem 9** (exogenous information). Let `P` be a transition matrix on the triples
`(s, a, z)` of the joint state-action pair of `N` agents and an exogenous state `z ∈ 𝒵`, `μ` an
occupancy whose marginals on every `(s_i, a_i, z)` are positive, `P^π_{iz}` agent `i`'s local
transition with exogenous information (Appendix J.1), and `E_i(P, 𝒵)` the measure of Eq. (13).

1. For every agent `i` and every optimal `P_{iz}` of Eq. (13) (the paper's
   `Σ_j x_j P^(j)_{iz}`): `‖P^π_{iz} − P_{iz}‖_∞ ≤ 2E_i(P, 𝒵)`, with `‖·‖_∞` the induced matrix
   norm (maximum absolute row sum).
2. For `0 ≤ γ < 1` and local rewards `r_i(s_i, a_i, z)` with `|r_i| ≤ r^i_max`, the global
   Q-value `Q` of `P` for `Σ_i r_i(s_i, a_i, z)` and the local Q-values `Q_{iz}` of `P^π_{iz}`
   satisfy, at every `(s, a, z)`,
   `|Q(s, a, z) − Σ_i Q_{iz}(s_i, a_i, z)| ≤ 4γ(Σ_i E_i(P, 𝒵) r^i_max)/(1 − γ)²`.

Source: Chen & Peng, Multi-agent Markov Entanglement, arXiv:2506.02385v3, Theorem 9, p.46, with
Eq. (13), p.46, and the model, local transition and Bellman equation of Appendix J.1, pp.44–45.

**Formalization Note.** `P` is any transition matrix on `JointZ S Z`; the paper's
`P(s′ | s, a, z) π(a′ | s′, z′) P(z′ | z)` is an instance. The Q-values are the Bellman solutions
(p.45: `Q^π_Az = (I − γP_Az)^{-1} r_Az`), the printed expectation having dropped `γ^t`; `π` may
depend on `z` (the model's `π : S × Z → Δ(Ã)`). `μ` need not be stationary or unique. The
optimal solution is quantified universally; matrix and vector `‖·‖_∞` bounds are stated row by
row and point by point. -/
theorem solution
    {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    {Z : Type*} [Fintype Z] [DecidableEq Z]
    (P : Matrix (JointZ S Z) (JointZ S Z) ℝ) (hP : IsTransitionMatrix P)
    (μ : JointZ S Z → ℝ) (hμ : IsOccupancyZ μ)
    (Pπ : ∀ i, Matrix (S i × Z) (S i × Z) ℝ) (hPπ : ∀ i, IsLocalTransitionZ i P μ (Pπ i)) :
    (∀ (i : Fin N) (Piz : Matrix (S i × Z) (S i × Z) ℝ), IsTransitionMatrix Piz →
        exoATVDist i P Piz = exoEntanglement i P →
        ∀ s : S i × Z, ∑ t, |Pπ i s t - Piz s t| ≤ 2 * exoEntanglement i P) ∧
    ∀ (γ : ℝ), 0 ≤ γ → γ < 1 →
      ∀ (r : ∀ i, S i × Z → ℝ) (rmax : Fin N → ℝ), (∀ i t, |r i t| ≤ rmax i) →
        ∀ (Q : JointZ S Z → ℝ) (Qloc : ∀ i, S i × Z → ℝ),
          IsBellmanQ P (fun p => ∑ i, r i (p.1 i, p.2)) γ Q →
          (∀ i, IsBellmanQ (Pπ i) (r i) γ (Qloc i)) →
          ∀ p : JointZ S Z, |Q p - ∑ i, Qloc i (p.1 i, p.2)| ≤
            4 * γ * (∑ i, exoEntanglement i P * rmax i) / (1 - γ) ^ 2 := by
              obtain ⟨hμnn, hμsum, hμpos⟩ := hμ
              have hiff : ∀ (i : Fin N) (q : JointZ S Z) (t : S i × Z),
                  (q.1 i = t.1 ∧ q.2 = t.2) ↔ ((q.1 i, q.2) = t) := by
                intro i q t
                constructor
                · rintro ⟨h1, h2⟩; ext <;> simp [h1, h2]
                · rintro rfl; simp
              have hcnn : ∀ (i : Fin N) (s : S i × Z) (p : JointZ S Z),
                  0 ≤ (if p.1 i = s.1 ∧ p.2 = s.2 then μ p else 0) := by
                intro i s p; split_ifs <;> simp [hμnn]
              have key : ∀ (i : Fin N) (Piz : Matrix (S i × Z) (S i × Z) ℝ) (s : S i × Z),
                  ∑ t, |Pπ i s t - Piz s t| ≤ 2 * exoATVDist i P Piz := by
                intro i Piz s
                have hm := hμpos i s
                have hrow : ∀ p : JointZ S Z,
                    ∑ t, |marginalZ i P p t - Piz (p.1 i, p.2) t| ≤ 2 * exoATVDist i P Piz := by
                  intro p
                  have : (1/2:ℝ) * ∑ t, |marginalZ i P p t - Piz (p.1 i, p.2) t| ≤ exoATVDist i P Piz :=
                    le_ciSup (f := fun p : JointZ S Z =>
                      (1/2:ℝ) * ∑ t, |marginalZ i P p t - Piz (p.1 i, p.2) t|) (Set.finite_range _).bddAbove p
                  linarith
                have h1 : ∀ t, marginalDistZ i μ s * |Pπ i s t - Piz s t| ≤
                    ∑ p : JointZ S Z, (if p.1 i = s.1 ∧ p.2 = s.2 then μ p else 0) *
                      |marginalZ i P p t - Piz (p.1 i, p.2) t| := by
                  intro t
                  have e : marginalDistZ i μ s * (Pπ i s t - Piz s t) =
                      ∑ p : JointZ S Z, (if p.1 i = s.1 ∧ p.2 = s.2 then μ p else 0) *
                        (marginalZ i P p t - Piz (p.1 i, p.2) t) := by
                    rw [mul_sub, hPπ i s t, marginalDistZ, Finset.sum_mul, ← Finset.sum_sub_distrib]
                    apply Finset.sum_congr rfl
                    intro p _
                    split_ifs with h
                    · have : (p.1 i, p.2) = s := (hiff i p s).1 h
                      rw [this]; ring
                    · ring
                  rw [← abs_of_pos hm, ← abs_mul, e]
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
                  apply Finset.sum_congr rfl
                  intro p _
                  rw [abs_mul, abs_of_nonneg (hcnn i s p)]
                have h2 : marginalDistZ i μ s * ∑ t, |Pπ i s t - Piz s t| ≤
                    marginalDistZ i μ s * (2 * exoATVDist i P Piz) := by
                  rw [Finset.mul_sum]
                  refine (Finset.sum_le_sum fun t _ => h1 t).trans ?_
                  rw [Finset.sum_comm]
                  simp_rw [← Finset.mul_sum]
                  rw [marginalDistZ, Finset.sum_mul]
                  apply Finset.sum_le_sum
                  intro p _
                  exact mul_le_mul_of_nonneg_left (hrow p) (hcnn i s p)
                exact le_of_mul_le_mul_left h2 hm
              refine ⟨fun i Piz _ hopt s => (key i Piz s).trans (by rw [hopt]), ?_⟩
              intro γ hγ0 hγ1 r rmax hr Q Qloc hQ hQloc p0
              have hmargQ : ∀ (i : Fin N) (q : JointZ S Z) (f : S i × Z → ℝ),
                  ∑ y, marginalZ i P q y * f y = ∑ q', P q q' * f (q'.1 i, q'.2) := by
                intro i q f
                unfold marginalZ
                simp_rw [Finset.sum_mul]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl
                intro q' _
                simp_rw [hiff i q', ite_mul, zero_mul]
                rw [Finset.sum_ite_eq]
                simp
              have hmargsum : ∀ (i : Fin N) (q : JointZ S Z), ∑ y, marginalZ i P q y = 1 := by
                intro i q
                have := hmargQ i q (fun _ => 1)
                simp only [mul_one] at this
                rw [this, hP.2 q]
              have hmargnn : ∀ (i : Fin N) (q : JointZ S Z) y, 0 ≤ marginalZ i P q y := by
                intro i q y
                unfold marginalZ
                apply Finset.sum_nonneg; intro q' _; split_ifs <;> simp [hP.1]
              have hPπnn : ∀ i s t, 0 ≤ Pπ i s t := by
                intro i s t
                have hm := hμpos i s
                have : 0 ≤ marginalDistZ i μ s * Pπ i s t := by
                  rw [hPπ i s t]
                  apply Finset.sum_nonneg; intro p _
                  exact mul_nonneg (hcnn i s p) (hmargnn i p t)
                exact (mul_nonneg_iff_of_pos_left hm).mp this
              have hPπsum : ∀ i s, ∑ t, Pπ i s t = 1 := by
                intro i s
                have hm := hμpos i s
                have : marginalDistZ i μ s * ∑ t, Pπ i s t = marginalDistZ i μ s * 1 := by
                  rw [Finset.mul_sum]
                  simp_rw [hPπ i s]
                  rw [Finset.sum_comm]
                  simp_rw [← Finset.mul_sum, hmargsum, mul_one]
                  rw [marginalDistZ]
                exact mul_left_cancel₀ hm.ne' this
              have h1γ : 0 < 1 - γ := sub_pos.2 hγ1
              have hQb : ∀ i y, |Qloc i y| ≤ rmax i / (1 - γ) := by
                intro i y
                have : Nonempty (S i × Z) := ⟨y⟩
                obtain ⟨y0, hy0⟩ := Finite.exists_max (fun y => |Qloc i y|)
                have hsum : |∑ t, Pπ i y0 t * Qloc i t| ≤ |Qloc i y0| := by
                  calc |∑ t, Pπ i y0 t * Qloc i t| ≤ ∑ t, |Pπ i y0 t * Qloc i t| :=
                        Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ t, Pπ i y0 t * |Qloc i y0| := by
                        apply Finset.sum_le_sum; intro t _
                        rw [abs_mul, abs_of_nonneg (hPπnn i y0 t)]
                        exact mul_le_mul_of_nonneg_left (hy0 t) (hPπnn i y0 t)
                    _ = |Qloc i y0| := by rw [← Finset.sum_mul, hPπsum, one_mul]
                have : |Qloc i y0| ≤ rmax i + γ * |Qloc i y0| := by
                  calc |Qloc i y0| = |r i y0 + γ * ∑ t, Pπ i y0 t * Qloc i t| := by rw [← hQloc i y0]
                    _ ≤ |r i y0| + |γ * ∑ t, Pπ i y0 t * Qloc i t| := abs_add_le _ _
                    _ ≤ rmax i + γ * |Qloc i y0| := by
                        rw [abs_mul, abs_of_nonneg hγ0]
                        exact add_le_add (hr i y0) (mul_le_mul_of_nonneg_left hsum hγ0)
                rw [le_div_iff₀ h1γ]
                nlinarith [hy0 y]
              have hdist : ∀ (i : Fin N) (q : JointZ S Z),
                  ∑ y, |marginalZ i P q y - Pπ i (q.1 i, q.2) y| ≤ 4 * exoEntanglement i P := by
                intro i q
                have h : ∀ Piz : Matrix (S i × Z) (S i × Z) ℝ,
                    ∑ y, |marginalZ i P q y - Pπ i (q.1 i, q.2) y| ≤ 4 * exoATVDist i P Piz := by
                  intro Piz
                  have hrow : (1/2:ℝ) * ∑ t, |marginalZ i P q t - Piz (q.1 i, q.2) t| ≤ exoATVDist i P Piz :=
                    le_ciSup (f := fun p : JointZ S Z =>
                      (1/2:ℝ) * ∑ t, |marginalZ i P p t - Piz (p.1 i, p.2) t|) (Set.finite_range _).bddAbove q
                  have hk := key i Piz (q.1 i, q.2)
                  have : ∑ y, |marginalZ i P q y - Pπ i (q.1 i, q.2) y| ≤
                      ∑ y, |marginalZ i P q y - Piz (q.1 i, q.2) y| + ∑ y, |Pπ i (q.1 i, q.2) y - Piz (q.1 i, q.2) y| := by
                    rw [← Finset.sum_add_distrib]
                    apply Finset.sum_le_sum; intro y _
                    rw [abs_sub_comm (Pπ i _ y)]
                    exact abs_sub_le _ _ _
                  linarith
                have hne : ({d : ℝ | ∃ Piz : Matrix (S i × Z) (S i × Z) ℝ,
                    IsTransitionMatrix Piz ∧ d = exoATVDist i P Piz}).Nonempty := by
                  refine ⟨_, fun _ y => if y = (q.1 i, q.2) then 1 else 0, ⟨?_, ?_⟩, rfl⟩
                  · intro a b; dsimp only; split_ifs <;> norm_num
                  · intro a; simp
                have : (∑ y, |marginalZ i P q y - Pπ i (q.1 i, q.2) y|) / 4 ≤ exoEntanglement i P := by
                  unfold exoEntanglement
                  apply le_csInf hne
                  rintro d ⟨Piz, _, rfl⟩
                  linarith [h Piz]
                linarith
              set D : JointZ S Z → ℝ := fun q => Q q - ∑ i, Qloc i (q.1 i, q.2) with hDdef
              have hD : ∀ q, D q = γ * ∑ q', P q q' * D q' +
                  γ * ∑ i, ∑ y, (marginalZ i P q y - Pπ i (q.1 i, q.2) y) * Qloc i y := by
                intro q
                have A : ∑ q', P q q' * D q' = ∑ q', P q q' * Q q' -
                    ∑ i, ∑ q', P q q' * Qloc i (q'.1 i, q'.2) := by
                  simp only [hDdef, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
                  rw [Finset.sum_comm (f := fun q' i => P q q' * Qloc i (q'.1 i, q'.2))]
                have B : ∀ i, ∑ y, (marginalZ i P q y - Pπ i (q.1 i, q.2) y) * Qloc i y =
                    ∑ q', P q q' * Qloc i (q'.1 i, q'.2) - ∑ y, Pπ i (q.1 i, q.2) y * Qloc i y := by
                  intro i
                  rw [← hmargQ, ← Finset.sum_sub_distrib]
                  apply Finset.sum_congr rfl; intro y _; ring
                rw [A, Finset.sum_congr rfl (fun i _ => B i)]
                simp only [hDdef]
                rw [hQ q, Finset.sum_congr rfl (fun i _ => hQloc i (q.1 i, q.2))]
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
                ring
              set C : ℝ := ∑ i, 4 * exoEntanglement i P * (rmax i / (1 - γ)) with hC
              have herr : ∀ q, |∑ i, ∑ y, (marginalZ i P q y - Pπ i (q.1 i, q.2) y) * Qloc i y| ≤ C := by
                intro q
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
                have hM : 0 ≤ rmax i / (1 - γ) := (abs_nonneg _).trans (hQb i (q.1 i, q.2))
                calc |∑ y, (marginalZ i P q y - Pπ i (q.1 i, q.2) y) * Qloc i y|
                    ≤ ∑ y, |(marginalZ i P q y - Pπ i (q.1 i, q.2) y) * Qloc i y| :=
                      Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ y, |marginalZ i P q y - Pπ i (q.1 i, q.2) y| * (rmax i / (1 - γ)) := by
                      apply Finset.sum_le_sum; intro y _
                      rw [abs_mul]
                      exact mul_le_mul_of_nonneg_left (hQb i y) (abs_nonneg _)
                  _ = (∑ y, |marginalZ i P q y - Pπ i (q.1 i, q.2) y|) * (rmax i / (1 - γ)) := by
                      rw [Finset.sum_mul]
                  _ ≤ 4 * exoEntanglement i P * (rmax i / (1 - γ)) :=
                      mul_le_mul_of_nonneg_right (hdist i q) hM
              have : Nonempty (JointZ S Z) := ⟨p0⟩
              obtain ⟨p1, hp1⟩ := Finite.exists_max (fun q => |D q|)
              have hb : |D p1| ≤ γ * |D p1| + γ * C := by
                have hs : |∑ q', P p1 q' * D q'| ≤ |D p1| := by
                  calc |∑ q', P p1 q' * D q'| ≤ ∑ q', |P p1 q' * D q'| := Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ q', P p1 q' * |D p1| := by
                        apply Finset.sum_le_sum; intro t _
                        rw [abs_mul, abs_of_nonneg (hP.1 p1 t)]
                        exact mul_le_mul_of_nonneg_left (hp1 t) (hP.1 p1 t)
                    _ = |D p1| := by rw [← Finset.sum_mul, hP.2, one_mul]
                conv_lhs => rw [hD p1]
                refine (abs_add_le _ _).trans ?_
                rw [abs_mul, abs_mul, abs_of_nonneg hγ0]
                exact add_le_add (mul_le_mul_of_nonneg_left hs hγ0)
                  (mul_le_mul_of_nonneg_left (herr p1) hγ0)
              have hCeq : C * (1 - γ) = 4 * ∑ i, exoEntanglement i P * rmax i := by
                rw [hC, Finset.sum_mul, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro i _
                field_simp
              have h0 : |D p0| ≤ |D p1| := hp1 p0
              show |D p0| ≤ _
              rw [le_div_iff₀ (by positivity)]
              have h3 : (1 - γ) * |D p1| ≤ γ * C := by linarith
              have h4 : (1 - γ) ^ 2 * |D p1| ≤ γ * (C * (1 - γ)) := by
                have := mul_le_mul_of_nonneg_left h3 h1γ.le
                nlinarith
              rw [hCeq] at h4
              nlinarith [mul_le_mul_of_nonneg_left h0 (sq_nonneg (1 - γ))]
