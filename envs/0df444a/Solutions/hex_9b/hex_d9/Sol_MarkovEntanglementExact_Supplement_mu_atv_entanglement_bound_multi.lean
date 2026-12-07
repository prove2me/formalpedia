-- Prove2me | solution 1 for MarkovEntanglementExact.Supplement.mu_atv_entanglement_bound_multi
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:45:23.669317+00:00
-- url     : https://prove2.me/submissions/0bb1ea7e-6cb8-4e83-b753-9bafa621059f

import Mathlib
import Definitions.hex_82.hex_7f.Def_markov_entanglement
import Definitions.hex_41.hex_64.Def_markov_entanglement_multi
import Definitions.hex_9e.hex_cd.Def_MarkovEntanglementExact_Supplement_IsOccupancyN
import Definitions.hex_07.hex_6c.Def_MarkovEntanglementExact_Supplement_muInducedNorm
import Definitions.hex_2c.hex_e2.Def_MarkovEntanglementExact_Supplement_muATVDistN
import Definitions.hex_18.hex_78.Def_MarkovEntanglementExact_Supplement_muEntanglementN

open scoped BigOperators
open MarkovEntanglement

open MarkovEntanglementExact
open MarkovEntanglementExact.Supplement

/-- **Theorem 6** (`N` agents, `μ`-weighted agent-wise total variation). Let `P` be a transition
matrix on the joint state-action pairs of `N` agents, `μ` a stationary distribution of `P` whose
agent marginals `μ_i` are positive, `P^π_i` the local transition of agent `i` (Appendix H), and
`E_i(P)` the measure of Eq. (8) under the `μ`-weighted agent-wise total variation distance.

1. For every agent `i` and every optimal solution `Q = Σ_j x_j P^(j)_1 ⊗ ⋯ ⊗ P^(j)_N ∈ P_SEP` of
   Eq. (8) for agent `i`, with `P_i = Σ_j x_j P^(j)_i`: `‖P^π_i − P_i‖_{μ_i,∞} ≤ 2E_i(P)`.
2. For `0 ≤ γ < 1` and local rewards with `|r_i| ≤ r^i_max`, the global Q-value `Q` of `P` for
   `Σ_i r_i(s_i, a_i)` and the local Q-values `Q_i` of `P^π_i` satisfy
   `‖Q(s, a) − Σ_i Q_i(s_i, a_i)‖_μ ≤ 4γ(Σ_i E_i(P) r^i_max)/(1 − γ)²`.

Source: Chen & Peng, Multi-agent Markov Entanglement, arXiv:2506.02385v3, Theorem 6, pp.21–22,
with Definition 10 and Eq. (8), p.21, Definition 8, p.19, and the local transition of
Appendix H, p.40.

**Formalization Note.** Agents have their own finite types `S i` of state-action pairs (the
paper's `|S_i| = |S|` is not needed) and `N` is arbitrary. `P` is any transition matrix on
`Joint S`; `μ` is stationary but not assumed unique, and positive only on agent marginals. The
local transition is the published `IsLocalTransitionN` (Appendix H's display multiplied by the
marginal); `μ^π_i` is the agent marginal `marginalDist i μ`. The decomposition `Q` is written with
the Bellman solutions (`IsBellmanQ`). -/
theorem solution
    {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (P : Matrix (Joint S) (Joint S) ℝ) (hP : IsTransitionMatrix P)
    (μ : Joint S → ℝ) (hμ : IsOccupancyN μ) (hstat : IsStationary P μ)
    (Pπ : ∀ i, Matrix (S i) (S i) ℝ) (hPπ : ∀ i, IsLocalTransitionN i P μ (Pπ i)) :
    (∀ (i : Fin N) (Q : Matrix (Joint S) (Joint S) ℝ) (K : ℕ) (x : Fin K → ℝ)
        (Pj : Fin K → ∀ j, Matrix (S j) (S j) ℝ),
        (∀ k j, IsTransitionMatrix (Pj k j)) → ∑ k, x k = 1 →
        Q = ∑ k, x k • tensorProdN (Pj k) → IsTransitionMatrix Q →
        muATVDistN i μ P Q = muEntanglementN i μ P →
          muInducedNorm (marginalDist i μ) (Pπ i - ∑ k, x k • Pj k i) ≤
            2 * muEntanglementN i μ P) ∧
    ∀ (γ : ℝ), 0 ≤ γ → γ < 1 →
      ∀ (r : ∀ i, S i → ℝ) (rmax : Fin N → ℝ), (∀ i s, |r i s| ≤ rmax i) →
        ∀ (Q : Joint S → ℝ) (Qloc : ∀ i, S i → ℝ),
          IsBellmanQ P (fun p => ∑ i, r i (p i)) γ Q →
          (∀ i, IsBellmanQ (Pπ i) (r i) γ (Qloc i)) →
          muNorm μ (fun p => Q p - ∑ i, Qloc i (p i)) ≤
            4 * γ * (∑ i, muEntanglementN i μ P * rmax i) / (1 - γ) ^ 2 := by
              classical
              obtain ⟨hμnn, hμsum, hμpos⟩ := hμ
              -- L0: pushing forward μ onto agent i
              have L0 : ∀ (i : Fin N) (f : S i → ℝ),
                  ∑ p : Joint S, μ p * f (p i) = ∑ s, marginalDist i μ s * f s := by
                intro i f
                unfold marginalDist
                simp_rw [Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun p _ => ?_)
                simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
              -- L1: separable matrices act on lifted vectors via the i-th local factor
              have L1 : ∀ (i : Fin N) (K : ℕ) (x : Fin K → ℝ) (Pj : Fin K → ∀ j, Matrix (S j) (S j) ℝ),
                  (∀ k j, IsTransitionMatrix (Pj k j)) → ∀ (y : S i → ℝ) (p : Joint S),
                  (Matrix.mulVec (∑ k, x k • tensorProdN (Pj k)) (fun q => y (q i))) p
                    = (Matrix.mulVec (∑ k, x k • Pj k i) y) (p i) := by
                intro i K x Pj hPj y p
                have key : ∀ k, ∑ q : Joint S, tensorProdN (Pj k) p q * y (q i)
                    = ∑ t, Pj k i (p i) t * y t := by
                  intro k
                  let w : ∀ j, S j → ℝ := Function.update (fun j (_ : S j) => (1:ℝ)) i y
                  have hw : ∀ q : Joint S, ∏ j, w j (q j) = y (q i) := by
                    intro q
                    rw [Finset.prod_eq_single i]
                    · simp [w]
                    · intro j _ hj
                      simp [w, Function.update_of_ne hj]
                    · simp
                  have h1 : ∑ q : Joint S, tensorProdN (Pj k) p q * y (q i)
                      = ∑ q : Joint S, ∏ j, (Pj k j (p j) (q j) * w j (q j)) := by
                    refine Finset.sum_congr rfl (fun q _ => ?_)
                    rw [Finset.prod_mul_distrib, hw]
                    rfl
                  rw [h1, ← Fintype.prod_sum (fun j t => Pj k j (p j) t * w j t)]
                  rw [Finset.prod_eq_single i]
                  · simp [w]
                  · intro j _ hj
                    simp only [w, Function.update_of_ne hj, mul_one]
                    exact (hPj k j).2 (p j)
                  · simp
                simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
                simp_rw [Finset.sum_mul]
                rw [Finset.sum_comm]
                conv_rhs => rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun k _ => ?_)
                simp_rw [mul_assoc, ← Finset.mul_sum]
                rw [key k]
              have LP : ∀ (i : Fin N) (y : S i → ℝ) (p : Joint S),
                  (Matrix.mulVec P (fun q => y (q i))) p = ∑ t, marginalN i P p t * y t := by
                intro i y p
                simp only [Matrix.mulVec, dotProduct, marginalN]
                simp_rw [Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun q _ => ?_)
                simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
              have L2 : ∀ (i : Fin N) (Q' : Matrix (Joint S) (Joint S) ℝ) (Pl : Matrix (S i) (S i) ℝ),
                  (∀ (y : S i → ℝ) (p : Joint S),
                    (Matrix.mulVec Q' (fun q => y (q i))) p = (Matrix.mulVec Pl y) (p i)) →
                  ∀ (y : S i → ℝ) (s : S i),
                    marginalDist i μ s * (Matrix.mulVec (Pπ i - Pl) y) s
                      = ∑ p : Joint S, (if p i = s then μ p else 0)
                          * (Matrix.mulVec (P - Q') (fun q => y (q i))) p := by
                intro i Q' Pl hQ y s
                rw [Matrix.sub_mulVec, Pi.sub_apply, mul_sub, Matrix.sub_mulVec]
                simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
                congr 1
                · have : marginalDist i μ s * (Matrix.mulVec (Pπ i) y) s
                      = ∑ t, (marginalDist i μ s * Pπ i s t) * y t := by
                    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
                  rw [this]
                  simp_rw [hPπ i s, LP, Finset.sum_mul, Finset.mul_sum, mul_assoc]
                  rw [Finset.sum_comm]
                · simp_rw [hQ]
                  unfold marginalDist
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl (fun p _ => ?_)
                  by_cases h : p i = s
                  · simp [h]
                  · simp [h]
              have L3 : ∀ (i : Fin N) (Q' : Matrix (Joint S) (Joint S) ℝ) (Pl : Matrix (S i) (S i) ℝ),
                  (∀ (y : S i → ℝ) (p : Joint S),
                    (Matrix.mulVec Q' (fun q => y (q i))) p = (Matrix.mulVec Pl y) (p i)) →
                  ∀ (y : S i → ℝ),
                    muNorm (marginalDist i μ) (Matrix.mulVec (Pπ i - Pl) y)
                      ≤ muNorm μ (Matrix.mulVec (P - Q') (fun q => y (q i))) := by
                intro i Q' Pl hQ y
                unfold muNorm
                have h1 : ∀ s, marginalDist i μ s * |(Matrix.mulVec (Pπ i - Pl) y) s|
                    ≤ ∑ p : Joint S, (if p i = s then μ p else 0)
                          * |(Matrix.mulVec (P - Q') (fun q => y (q i))) p| := by
                  intro s
                  rw [← abs_of_pos (hμpos i s), ← abs_mul, L2 i Q' Pl hQ y s]
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
                  refine Finset.sum_congr rfl (fun p _ => ?_)
                  rw [abs_mul]
                  congr 1
                  split_ifs
                  · exact abs_of_nonneg (hμnn p)
                  · simp
                refine (Finset.sum_le_sum (fun s _ => h1 s)).trans (le_of_eq ?_)
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun p _ => ?_)
                simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
              have Lbdd : ∀ (i : Fin N) (M : Matrix (Joint S) (Joint S) ℝ),
                  BddAbove (Set.range fun x : {x : S i → ℝ // ‖x‖ = 1} =>
                    muNorm μ (Matrix.mulVec M (fun q => x.1 (q i)))) := by
                intro i M
                refine ⟨∑ p, μ p * ∑ q, |M p q|, ?_⟩
                rintro _ ⟨x, rfl⟩
                unfold muNorm
                refine Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left ?_ (hμnn p))
                simp only [Matrix.mulVec, dotProduct]
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun q _ => ?_))
                rw [abs_mul]
                have : |x.1 (q i)| ≤ 1 := by
                  have := norm_le_pi_norm x.1 (q i)
                  rw [x.2, Real.norm_eq_abs] at this
                  exact this
                nlinarith [abs_nonneg (M p q)]
              have LmuSmul : ∀ (c : ℝ) (v : Joint S → ℝ), 0 ≤ c → muNorm μ (c • v) = c * muNorm μ v := by
                intro c v hc
                unfold muNorm
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun p _ => ?_)
                simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
                ring
              have L4 : ∀ (i : Fin N) (M : Matrix (Joint S) (Joint S) ℝ) (y : S i → ℝ),
                  muNorm μ (Matrix.mulVec M (fun q => y (q i)))
                    ≤ ‖y‖ * ⨆ x : {x : S i → ℝ // ‖x‖ = 1}, muNorm μ (Matrix.mulVec M (fun q => x.1 (q i))) := by
                intro i M y
                by_cases hy : y = 0
                · subst hy
                  have : (fun q : Joint S => (0 : S i → ℝ) (q i)) = 0 := rfl
                  rw [this, Matrix.mulVec_zero]
                  simp [muNorm]
                · have hc : 0 < ‖y‖ := norm_pos_iff.mpr hy
                  set z : S i → ℝ := ‖y‖⁻¹ • y with hz
                  have hz1 : ‖z‖ = 1 := by
                    rw [hz, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc.ne']
                  have hlift : (fun q : Joint S => y (q i)) = ‖y‖ • (fun q : Joint S => z (q i)) := by
                    funext q
                    simp only [hz, Pi.smul_apply, smul_eq_mul]
                    field_simp
                  rw [hlift, Matrix.mulVec_smul, LmuSmul _ _ hc.le]
                  exact mul_le_mul_of_nonneg_left (le_ciSup (Lbdd i M) ⟨z, hz1⟩) hc.le
              have LmuNN : ∀ v : Joint S → ℝ, 0 ≤ muNorm μ v :=
                fun v => Finset.sum_nonneg (fun p _ => mul_nonneg (hμnn p) (abs_nonneg _))
              have LsupNN : ∀ (i : Fin N) (M : Matrix (Joint S) (Joint S) ℝ),
                  0 ≤ ⨆ x : {x : S i → ℝ // ‖x‖ = 1}, muNorm μ (Matrix.mulVec M (fun q => x.1 (q i))) :=
                fun i M => Real.iSup_nonneg (fun x => LmuNN _)
              have Lact : ∀ (i : Fin N) (Q' : Matrix (Joint S) (Joint S) ℝ), IsSeparableN Q' →
                  ∃ Pl : Matrix (S i) (S i) ℝ, ∀ (y : S i → ℝ) (p : Joint S),
                    (Matrix.mulVec Q' (fun q => y (q i))) p = (Matrix.mulVec Pl y) (p i) := by
                intro i Q' hQ'
                obtain ⟨K, x, Pj, hPj, _, hQ⟩ := hQ'
                exact ⟨∑ k, x k • Pj k i, fun y p => by rw [hQ]; exact L1 i K x Pj hPj y p⟩
              refine ⟨?_, ?_⟩
              · intro i Q K x Pj hPj hx hQ hQT hopt
                have hQact : ∀ (y : S i → ℝ) (p : Joint S),
                    (Matrix.mulVec Q (fun q => y (q i))) p = (Matrix.mulVec (∑ k, x k • Pj k i) y) (p i) := by
                  intro y p; rw [hQ]; exact L1 i K x Pj hPj y p
                unfold muInducedNorm
                have h2 : 2 * muEntanglementN i μ P
                    = ⨆ x : {x : S i → ℝ // ‖x‖ = 1}, muNorm μ (Matrix.mulVec (P - Q) (fun q => x.1 (q i))) := by
                  rw [← hopt]; unfold muATVDistN; ring
                rw [h2]
                refine Real.iSup_le (fun y => ?_) (LsupNN i (P - Q))
                exact (L3 i Q _ hQact y.1).trans (le_ciSup (Lbdd i (P - Q)) y)
              · intro γ hγ0 hγ1 r rmax hr Qv Qloc hQB hQlocB
                -- nonempty joint space
                have hne : (Finset.univ : Finset (Joint S)).Nonempty := by
                  by_contra h
                  rw [Finset.not_nonempty_iff_eq_empty] at h
                  rw [h, Finset.sum_empty] at hμsum
                  norm_num at hμsum
                obtain ⟨p0, _⟩ := hne
                have hrmax : ∀ i, 0 ≤ rmax i := fun i => (abs_nonneg _).trans (hr i (p0 i))
                -- marginalN rows
                have hmN : ∀ (i : Fin N) (p : Joint S) (t : S i), 0 ≤ marginalN i P p t := by
                  intro i p t
                  unfold marginalN
                  exact Finset.sum_nonneg (fun q _ => by split_ifs <;> simp [hP.1 p q])
                have hmN1 : ∀ (i : Fin N) (p : Joint S), ∑ t, marginalN i P p t = 1 := by
                  intro i p
                  unfold marginalN
                  rw [Finset.sum_comm]
                  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
                  exact hP.2 p
                have hPπT : ∀ i, IsTransitionMatrix (Pπ i) := by
                  intro i
                  refine ⟨fun s t => ?_, fun s => ?_⟩
                  · have h := hPπ i s t
                    have h0 : 0 ≤ marginalDist i μ s * Pπ i s t := by
                      rw [h]
                      exact Finset.sum_nonneg (fun p _ => mul_nonneg (by split_ifs <;> simp [hμnn p]) (hmN i p t))
                    by_contra hneg
                    replace hneg := not_le.mp hneg
                    have := mul_neg_of_pos_of_neg (hμpos i s) hneg
                    linarith
                  · have h : marginalDist i μ s * ∑ t, Pπ i s t = marginalDist i μ s * 1 := by
                      rw [Finset.mul_sum]
                      simp_rw [hPπ i s]
                      rw [Finset.sum_comm]
                      simp_rw [← Finset.mul_sum, hmN1, mul_one]
                      rfl
                    exact mul_left_cancel₀ (hμpos i s).ne' h
                -- local Q bound
                have hQloc : ∀ i, ‖Qloc i‖ ≤ rmax i / (1 - γ) := by
                  intro i
                  have h1 : ‖Qloc i‖ ≤ rmax i + γ * ‖Qloc i‖ := by
                    refine (pi_norm_le_iff_of_nonneg (add_nonneg (hrmax i) (mul_nonneg hγ0 (norm_nonneg _)))).mpr (fun s => ?_)
                    rw [Real.norm_eq_abs, hQlocB i s]
                    refine (abs_add_le _ _).trans (add_le_add (hr i s) ?_)
                    rw [abs_mul, abs_of_nonneg hγ0]
                    refine mul_le_mul_of_nonneg_left ?_ hγ0
                    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                    calc ∑ t, |Pπ i s t * Qloc i t| ≤ ∑ t, Pπ i s t * ‖Qloc i‖ := by
                          refine Finset.sum_le_sum (fun t _ => ?_)
                          rw [abs_mul, abs_of_nonneg ((hPπT i).1 s t)]
                          refine mul_le_mul_of_nonneg_left ?_ ((hPπT i).1 s t)
                          have := norm_le_pi_norm (Qloc i) t
                          rwa [Real.norm_eq_abs] at this
                      _ = ‖Qloc i‖ := by rw [← Finset.sum_mul, (hPπT i).2 s, one_mul]
                  rw [le_div_iff₀ (by linarith)]
                  linarith
                -- the set defining E_i is nonempty
                have hsetne : ∀ i : Fin N, ({d : ℝ | ∃ Q : Matrix (Joint S) (Joint S) ℝ,
                    IsSeparableN Q ∧ IsTransitionMatrix Q ∧ d = muATVDistN i μ P Q} : Set ℝ).Nonempty := by
                  intro i
                  refine ⟨_, tensorProdN (fun j => (1 : Matrix (S j) (S j) ℝ)), ?_, ?_, rfl⟩
                  · refine ⟨1, fun _ => 1, fun _ j => (1 : Matrix (S j) (S j) ℝ), ?_, ?_, ?_⟩
                    · intro k j
                      refine ⟨fun a b => ?_, fun a => ?_⟩
                      · show (0:ℝ) ≤ (1 : Matrix (S j) (S j) ℝ) a b
                        rw [Matrix.one_apply]; split_ifs <;> norm_num
                      · show ∑ b, (1 : Matrix (S j) (S j) ℝ) a b = 1
                        simp [Matrix.one_apply]
                    · simp
                    · simp
                  · refine ⟨fun a b => ?_, fun a => ?_⟩
                    · unfold tensorProdN
                      exact Finset.prod_nonneg (fun j _ => by
                        show (0:ℝ) ≤ (1 : Matrix (S j) (S j) ℝ) (a j) (b j)
                        rw [Matrix.one_apply]; split_ifs <;> norm_num)
                    · unfold tensorProdN
                      rw [← Fintype.prod_sum (fun j t => (1 : Matrix (S j) (S j) ℝ) (a j) t)]
                      simp [Matrix.one_apply]
                have hEnn : ∀ i : Fin N, 0 ≤ muEntanglementN i μ P := by
                  intro i
                  unfold muEntanglementN
                  refine Real.sInf_nonneg (fun d hd => ?_)
                  obtain ⟨Q', _, _, rfl⟩ := hd
                  unfold muATVDistN
                  exact mul_nonneg (by norm_num) (LsupNN i _)
                -- per-agent bound
                have hT : ∀ (i : Fin N) (v : S i → ℝ),
                    muNorm μ (fun p => (Matrix.mulVec P (fun q => v (q i))) p - (Matrix.mulVec (Pπ i) v) (p i))
                      ≤ 4 * muEntanglementN i μ P * ‖v‖ := by
                  intro i v
                  have hd : ∀ d ∈ ({d : ℝ | ∃ Q : Matrix (Joint S) (Joint S) ℝ,
                      IsSeparableN Q ∧ IsTransitionMatrix Q ∧ d = muATVDistN i μ P Q} : Set ℝ),
                      muNorm μ (fun p => (Matrix.mulVec P (fun q => v (q i))) p - (Matrix.mulVec (Pπ i) v) (p i))
                        ≤ 4 * ‖v‖ * d := by
                    rintro d ⟨Q', hsep, _, rfl⟩
                    obtain ⟨Pl, hPl⟩ := Lact i Q' hsep
                    have hsplit : ∀ p, (Matrix.mulVec P (fun q => v (q i))) p - (Matrix.mulVec (Pπ i) v) (p i)
                        = (Matrix.mulVec (P - Q') (fun q => v (q i))) p - (Matrix.mulVec (Pπ i - Pl) v) (p i) := by
                      intro p
                      rw [Matrix.sub_mulVec, Matrix.sub_mulVec]
                      simp only [Pi.sub_apply]
                      rw [hPl]
                      ring
                    have hA := L4 i (P - Q') v
                    have hB := L3 i Q' Pl hPl v
                    have hsum : muNorm μ (fun p => (Matrix.mulVec P (fun q => v (q i))) p - (Matrix.mulVec (Pπ i) v) (p i))
                        ≤ muNorm μ (Matrix.mulVec (P - Q') (fun q => v (q i)))
                          + muNorm (marginalDist i μ) (Matrix.mulVec (Pπ i - Pl) v) := by
                      unfold muNorm
                      rw [← L0 i (fun s => |(Matrix.mulVec (Pπ i - Pl) v) s|), ← Finset.sum_add_distrib]
                      refine Finset.sum_le_sum (fun p _ => ?_)
                      dsimp only
                      rw [hsplit p, ← mul_add]
                      exact mul_le_mul_of_nonneg_left (abs_sub _ _) (hμnn p)
                    unfold muATVDistN
                    linarith
                  by_cases hv : ‖v‖ = 0
                  · obtain ⟨d, hdmem⟩ := hsetne i
                    have := hd d hdmem
                    rw [hv] at this ⊢
                    simp only [mul_zero, zero_mul] at this ⊢
                    exact this
                  · have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
                    have hle : muNorm μ (fun p => (Matrix.mulVec P (fun q => v (q i))) p - (Matrix.mulVec (Pπ i) v) (p i))
                        / (4 * ‖v‖) ≤ muEntanglementN i μ P := by
                      unfold muEntanglementN
                      refine le_csInf (hsetne i) (fun d hdmem => ?_)
                      rw [div_le_iff₀ (by positivity)]
                      have := hd d hdmem
                      linarith
                    rw [div_le_iff₀ (by positivity)] at hle
                    linarith
                obtain ⟨T, hTdef⟩ : ∃ T : Fin N → Joint S → ℝ, ∀ i p,
                    T i p = (Matrix.mulVec P (fun q => Qloc i (q i))) p - (Matrix.mulVec (Pπ i) (Qloc i)) (p i) :=
                  ⟨_, fun _ _ => rfl⟩
                obtain ⟨D, hDdef⟩ : ∃ D : Joint S → ℝ, ∀ p, D p = Qv p - ∑ i, Qloc i (p i) :=
                  ⟨_, fun _ => rfl⟩
                have hD : ∀ p, D p = γ * (∑ q, P p q * D q + ∑ i, T i p) := by
                  intro p
                  simp only [hDdef, hTdef, Matrix.mulVec, dotProduct]
                  rw [hQB p]
                  simp only [fun i => hQlocB i (p i)]
                  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_add_distrib]
                  rw [Finset.sum_comm (f := fun x y => P p x * Qloc y (x y))]
                  simp only [← Finset.mul_sum]
                  ring
                have hDabs : ∀ p, |D p| ≤ γ * ∑ q, P p q * |D q| + γ * ∑ i, |T i p| := by
                  intro p
                  rw [hD p, abs_mul, abs_of_nonneg hγ0]
                  have h1 : |∑ q, P p q * D q| ≤ ∑ q, P p q * |D q| := by
                    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
                    refine Finset.sum_congr rfl (fun q _ => ?_)
                    rw [abs_mul, abs_of_nonneg (hP.1 p q)]
                  have h2 : |∑ i, T i p| ≤ ∑ i, |T i p| := Finset.abs_sum_le_sum_abs _ _
                  have := mul_le_mul_of_nonneg_left
                    ((abs_add_le (∑ q, P p q * D q) (∑ i, T i p)).trans (add_le_add h1 h2)) hγ0
                  linarith
                have hmain : muNorm μ D ≤ γ * muNorm μ D + γ * ∑ i, muNorm μ (T i) := by
                  unfold muNorm
                  calc ∑ p, μ p * |D p| ≤ ∑ p, μ p * (γ * ∑ q, P p q * |D q| + γ * ∑ i, |T i p|) :=
                        Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (hDabs p) (hμnn p))
                    _ = γ * ∑ q, (∑ p, μ p * P p q) * |D q| + γ * ∑ i, ∑ p, μ p * |T i p| := by
                        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
                        rw [Finset.sum_comm (f := fun x y => μ x * (γ * (P x y * |D y|)))]
                        rw [Finset.sum_comm (f := fun x y => μ x * (γ * |T y x|))]
                        congr 1
                        · refine Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun p _ => ?_)); ring
                        · refine Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun p _ => ?_)); ring
                    _ = γ * ∑ q, μ q * |D q| + γ * ∑ i, ∑ p, μ p * |T i p| := by
                        rw [Finset.sum_congr rfl (fun q _ => by rw [hstat q] :
                          ∀ q ∈ Finset.univ, (∑ p, μ p * P p q) * |D q| = μ q * |D q|)]
                have hTi : ∀ i, muNorm μ (T i) ≤ 4 * muEntanglementN i μ P * (rmax i / (1 - γ)) := by
                  intro i
                  have hTe : T i = fun p => (Matrix.mulVec P (fun q => Qloc i (q i))) p
                      - (Matrix.mulVec (Pπ i) (Qloc i)) (p i) := funext (hTdef i)
                  rw [hTe]
                  refine (hT i (Qloc i)).trans ?_
                  exact mul_le_mul_of_nonneg_left (hQloc i) (by linarith [hEnn i])
                have hsumT : ∑ i, muNorm μ (T i) ≤ 4 * (∑ i, muEntanglementN i μ P * rmax i) / (1 - γ) := by
                  refine (Finset.sum_le_sum (fun i _ => hTi i)).trans (le_of_eq ?_)
                  rw [Finset.mul_sum, Finset.sum_div]
                  refine Finset.sum_congr rfl (fun i _ => ?_)
                  ring
                have hDe : (fun p => Qv p - ∑ i, Qloc i (p i)) = D := funext (fun p => (hDdef p).symm)
                rw [hDe]
                have h1g : 0 < 1 - γ := by linarith
                have hstep : (1 - γ) * muNorm μ D ≤ γ * (4 * (∑ i, muEntanglementN i μ P * rmax i) / (1 - γ)) := by
                  have := mul_le_mul_of_nonneg_left hsumT hγ0
                  linarith
                rw [le_div_iff₀ (by positivity)]
                rw [mul_div_assoc', le_div_iff₀ h1g] at hstep
                nlinarith
