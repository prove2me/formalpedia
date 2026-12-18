-- Prove2me | solution 1 for DepolGaussian.lemma_IV_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:17:54.236877+00:00
-- url     : https://prove2.me/submissions/9f317e06-f85e-4437-80cd-4c7bf68ddf37

import Mathlib
import Definitions.hex_a8.hex_4c.Def_DepolGaussian_Bosonic
import Definitions.hex_04.hex_d9.Def_DepolGaussian_Qubits
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators

set_option autoImplicit false

open scoped ComplexConjugate ComplexOrder ENNReal
open Filter Topology

open DepolGaussian

namespace W64IV5

/-- Loss amplitude `√(C(k,u) T^{k−u} (1−T)^u)`. -/
noncomputable def ell (T : ℝ) (k u : ℕ) : ℝ := Real.sqrt ((k.choose u : ℝ) * T ^ (k - u) * (1 - T) ^ u)

/-- Amplifier amplitude `√(C(m+t,t) (G−1)^t / G^{m+t+1})`. -/
noncomputable def gam (G : ℝ) (m t : ℕ) : ℝ :=
  Real.sqrt (((m + t).choose t : ℝ) * (G - 1) ^ t / G ^ (m + t + 1))

lemma lossKraus_eq (T : ℝ) (u i k : ℕ) :
    lossKraus T u i k = if k = i + u then (ell T k u : ℂ) else 0 := rfl

lemma ampKraus_eq (G : ℝ) (t i k : ℕ) :
    ampKraus G t i k = if i = k + t then (gam G k t : ℂ) else 0 := rfl

lemma fockEmbed_single (K : ℕ) (k k' : Fin (K + 1)) (m n : ℕ) :
    fockEmbed K (Matrix.single k k' (1 : ℂ)) m n = if m = k ∧ n = k' then 1 else 0 := by
  unfold fockEmbed
  by_cases h : m < K + 1 ∧ n < K + 1
  · rw [dif_pos h, Matrix.single_apply]
    have e1 : (k = (⟨m, h.1⟩ : Fin (K + 1))) ↔ m = (k : ℕ) := by
      constructor
      · intro e; rw [e]
      · intro e; exact Fin.ext e.symm
    have e2 : (k' = (⟨n, h.2⟩ : Fin (K + 1))) ↔ n = (k' : ℕ) := by
      constructor
      · intro e; rw [e]
      · intro e; exact Fin.ext e.symm
    simp only [e1, e2]
  · rw [dif_neg h]
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact h ⟨k.2, k'.2⟩

/-- The pure-loss channel on `|k⟩⟨k'|`. -/
lemma pureLoss_single (K : ℕ) (T : ℝ) (k k' : Fin (K + 1)) (a b : ℕ) :
    pureLoss T (fockEmbed K (Matrix.single k k' (1 : ℂ))) a b =
      ∑ u ∈ Finset.range (K + 1),
        (if (k : ℕ) = a + u ∧ (k' : ℕ) = b + u then (ell T k u : ℂ) * (ell T k' u : ℂ) else 0) := by
  unfold pureLoss krausMap
  have hin : ∀ u : ℕ, (∑' m, ∑' n, lossKraus T u a m *
      fockEmbed K (Matrix.single k k' (1 : ℂ)) m n * conj (lossKraus T u b n)) =
      lossKraus T u a k * conj (lossKraus T u b k') := by
    intro u
    rw [tsum_eq_single (k : ℕ)]
    · rw [tsum_eq_single (k' : ℕ)]
      · rw [fockEmbed_single, if_pos ⟨rfl, rfl⟩, mul_one]
      · intro n hn
        rw [fockEmbed_single, if_neg (fun h => hn h.2)]; simp
    · intro m hm
      simp [fockEmbed_single, hm]
  simp_rw [hin]
  rw [tsum_eq_sum (s := Finset.range (K + 1))]
  · apply Finset.sum_congr rfl
    intro u _
    rw [lossKraus_eq, lossKraus_eq]
    by_cases h1 : (k : ℕ) = a + u
    · by_cases h2 : (k' : ℕ) = b + u
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, Complex.conj_ofReal]
      · have h3 : ¬ ((k : ℕ) = a + u ∧ (k' : ℕ) = b + u) := fun h => h2 h.2
        rw [if_neg h3, if_neg h2]; simp
    · have h3 : ¬ ((k : ℕ) = a + u ∧ (k' : ℕ) = b + u) := fun h => h1 h.1
      rw [if_neg h3, if_neg h1]; simp
  · intro u hu
    rw [Finset.mem_range] at hu
    rw [lossKraus_eq, if_neg]
    · simp
    · intro h; have := k.2; omega


/-- The amplifier on an arbitrary operator, entrywise (finite sum). -/
lemma amplifier_apply (G : ℝ) (Y : Matrix ℕ ℕ ℂ) (i j n : ℕ) (hi : i < n) :
    amplifier G Y i j = ∑ t ∈ Finset.range n,
      (if t ≤ i ∧ t ≤ j then (gam G (i - t) t : ℂ) * Y (i - t) (j - t) * (gam G (j - t) t : ℂ)
        else 0) := by
  unfold amplifier krausMap
  have hin : ∀ t : ℕ, (∑' m, ∑' n', ampKraus G t i m * Y m n' * conj (ampKraus G t j n')) =
      (if t ≤ i ∧ t ≤ j then (gam G (i - t) t : ℂ) * Y (i - t) (j - t) * (gam G (j - t) t : ℂ)
        else 0) := by
    intro t
    by_cases ht : t ≤ i ∧ t ≤ j
    · rw [if_pos ht, tsum_eq_single (i - t)]
      · rw [tsum_eq_single (j - t)]
        · rw [ampKraus_eq, ampKraus_eq, if_pos (by omega), if_pos (by omega), Complex.conj_ofReal]
        · intro n' hn'
          rw [ampKraus_eq G t j n', if_neg (by omega)]; simp
      · intro m hm
        rw [ampKraus_eq G t i m, if_neg (by omega)]; simp
    · rw [if_neg ht]
      by_cases hti : t ≤ i
      · have htj : ¬ t ≤ j := fun h => ht ⟨hti, h⟩
        have hz : ∀ n', ampKraus G t j n' = 0 := by
          intro n'; rw [ampKraus_eq, if_neg (by omega)]
        simp [hz]
      · have hz : ∀ m, ampKraus G t i m = 0 := by
          intro m; rw [ampKraus_eq, if_neg (by omega)]
        simp [hz]
  simp_rw [hin]
  rw [tsum_eq_sum (s := Finset.range n)]
  intro t ht
  rw [Finset.mem_range] at ht
  rw [if_neg (by omega)]

/-- The vectors `β_{t,u} = (1 ⊗ A_t)(1 ⊗ K_u) ψ`. -/
noncomputable def beta {K r : ℕ} (ψ : Fin r × Fin (K + 1) → ℂ) (G T : ℝ) (t u : ℕ)
    (x : Fin r × ℕ) : ℂ :=
  if t ≤ x.2 then (gam G (x.2 - t) t : ℂ) *
    ∑ k : Fin (K + 1), (if (k : ℕ) = x.2 - t + u then ψ (x.1, k) * (ell T k u : ℂ) else 0)
  else 0

lemma ite_sum' {ι : Type} (c : Prop) [Decidable c] (s : Finset ι) (f : ι → ℂ) :
    (if c then ∑ i ∈ s, f i else 0) = ∑ i ∈ s, (if c then f i else 0) := by
  split_ifs <;> simp

lemma point (a b gx gy lk lk' : ℂ) (cx cy ck ck' : Prop) [Decidable cx] [Decidable cy]
    [Decidable ck] [Decidable ck'] (hgy : conj gy = gy) (hlk : conj lk' = lk') :
    a * conj b * (if cx ∧ cy then gx * (if ck ∧ ck' then lk * lk' else 0) * gy else 0) =
      (if cx then gx * (if ck then a * lk else 0) else 0) *
        conj (if cy then gy * (if ck' then b * lk' else 0) else 0) := by
  split_ifs <;> simp_all [map_mul] <;> ring

lemma rhs_expand {K : ℕ} (c c' : Prop) [Decidable c] [Decidable c'] (g g' : ℂ)
    (f f' : Fin (K + 1) → ℂ) :
    (if c then g * ∑ k, f k else 0) * conj (if c' then g' * ∑ k, f' k else 0) =
      ∑ k, ∑ k', (if c then g * f k else 0) * conj (if c' then g' * f' k' else 0) := by
  by_cases hc : c <;> by_cases hc' : c'
  · simp only [if_pos hc, if_pos hc']
    rw [Finset.mul_sum, Finset.mul_sum, map_sum, Finset.sum_mul_sum]
  · simp [hc, hc']
  · simp [hc, hc']
  · simp [hc, hc']

lemma ampliate_entry {K r : ℕ} (ψ : Fin r × Fin (K + 1) → ℂ) (G T : ℝ) (x y : Fin r × ℕ)
    (n : ℕ) (hx : x.2 < n) :
    ampliate (cutFock K (fun Y => amplifier G (pureLoss T Y))) (pureState ψ) x y =
      ∑ t ∈ Finset.range n, ∑ u ∈ Finset.range (K + 1),
        beta ψ G T t u x * conj (beta ψ G T t u y) := by
  simp only [ampliate, cutFock, pureState]
  have h1 : ∀ k k' : Fin (K + 1),
      ψ (x.1, k) * conj (ψ (y.1, k')) *
        amplifier G (pureLoss T (fockEmbed K (Matrix.single k k' 1))) x.2 y.2 =
      ∑ t ∈ Finset.range n, ∑ u ∈ Finset.range (K + 1),
        ψ (x.1, k) * conj (ψ (y.1, k')) *
          (if t ≤ x.2 ∧ t ≤ y.2 then (gam G (x.2 - t) t : ℂ) *
            (if (k : ℕ) = x.2 - t + u ∧ (k' : ℕ) = y.2 - t + u then
              (ell T k u : ℂ) * (ell T k' u : ℂ) else 0) *
            (gam G (y.2 - t) t : ℂ) else 0) := by
    intro k k'
    rw [amplifier_apply G _ x.2 y.2 n hx, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [← Finset.mul_sum]
    congr 1
    rw [← ite_sum']
    congr 1
    rw [pureLoss_single, Finset.mul_sum, Finset.sum_mul]
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (K + 1))))
    (t := Finset.range n)]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (K + 1))))
    (t := Finset.range (K + 1))]
  apply Finset.sum_congr rfl
  intro u _
  simp only [beta]
  rw [rhs_expand]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro k' _
  exact point _ _ _ _ _ _ _ _ _ _ (Complex.conj_ofReal _) (Complex.conj_ofReal _)


/-! ### Trace-norm estimates -/

lemma unitary_norm {s : Type} [Fintype s] [DecidableEq s] (U : Matrix s s ℂ)
    (hU : U ∈ Matrix.unitaryGroup s ℂ) (V : EuclideanSpace ℂ s) :
    ‖Matrix.toEuclideanLin U V‖ = ‖V‖ := by
  have hUU : U.conjTranspose * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hU
  have h2 : LinearMap.adjoint (Matrix.toEuclideanLin U) (Matrix.toEuclideanLin U V) = V := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, hUU,
      Matrix.one_mulVec, WithLp.toLp_ofLp]
  have h3 : inner ℂ (Matrix.toEuclideanLin U V) (Matrix.toEuclideanLin U V) = inner ℂ V V := by
    rw [← LinearMap.adjoint_inner_left, h2]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h3
  have h4 : ‖Matrix.toEuclideanLin U V‖ ^ 2 = ‖V‖ ^ 2 := by exact_mod_cast h3
  have := norm_nonneg (Matrix.toEuclideanLin U V)
  have := norm_nonneg V
  nlinarith [sq_nonneg (‖Matrix.toEuclideanLin U V‖ - ‖V‖), sq_nonneg (‖Matrix.toEuclideanLin U V‖ + ‖V‖)]

lemma unitary_bound {s : Type} [Fintype s] [DecidableEq s] (U : Matrix s s ℂ)
    (hU : U ∈ Matrix.unitaryGroup s ℂ) (v w : s → ℂ) :
    ‖∑ a, ∑ b, U a b * v b * conj (w a)‖ ≤
      Real.sqrt (∑ a, ‖v a‖ ^ 2) * Real.sqrt (∑ a, ‖w a‖ ^ 2) := by
  set V : EuclideanSpace ℂ s := WithLp.toLp 2 v
  set W : EuclideanSpace ℂ s := WithLp.toLp 2 w
  have e1 : ∑ a, ∑ b, U a b * v b * conj (w a) = inner ℂ W (Matrix.toEuclideanLin U V) := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, W, V, RCLike.inner_apply,
      Finset.sum_mul]
    try (apply Finset.sum_congr rfl; intro b _; ring)
  rw [e1]
  calc ‖inner ℂ W (Matrix.toEuclideanLin U V)‖ ≤ ‖W‖ * ‖Matrix.toEuclideanLin U V‖ :=
        norm_inner_le_norm _ _
    _ = ‖V‖ * ‖W‖ := by rw [unitary_norm U hU, mul_comm]
    _ = _ := by rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]


/-! ### Norm bounds for the vectors -/

lemma gam_sq_hasSum (G : ℝ) (hG : 1 ≤ G) (m : ℕ) : HasSum (fun t => gam G m t ^ 2) 1 := by
  have hG0 : 0 < G := by linarith
  have hnn : ∀ t, 0 ≤ ((m + t).choose t : ℝ) * (G - 1) ^ t / G ^ (m + t + 1) := by
    intro t
    apply div_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith) _)) (by positivity)
  have hsq : ∀ t, gam G m t ^ 2 = ((t + m).choose m : ℝ) * ((G - 1) / G) ^ t / G ^ (m + 1) := by
    intro t
    rw [gam, Real.sq_sqrt (hnn t), Nat.add_comm m t, Nat.choose_symm_add, div_pow]
    field_simp
    ring
  simp_rw [hsq]
  have hr : ‖(G - 1) / G‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hG0.le), div_lt_one hG0]
    linarith
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one m hr).div_const (G ^ (m + 1))
  have h1 : 1 - (G - 1) / G = 1 / G := by field_simp; ring
  have hv : 1 / (1 - (G - 1) / G) ^ (m + 1) / G ^ (m + 1) = 1 := by
    rw [h1, one_div_pow, one_div_one_div, div_self (pow_ne_zero _ hG0.ne')]
  rw [hv] at h
  exact h

lemma gam_sq_partial (G : ℝ) (hG : 1 ≤ G) (m n : ℕ) :
    ∑ t ∈ Finset.range n, gam G m t ^ 2 ≤ 1 :=
  sum_le_hasSum _ (fun t _ => sq_nonneg _) (gam_sq_hasSum G hG m)

lemma reindex (n t : ℕ) (F : ℕ → ℝ) (hF : ∀ m, 0 ≤ F m) :
    ∑ i ∈ Finset.range n, (if t ≤ i then F (i - t) else 0) ≤ ∑ m ∈ Finset.range n, F m := by
  have e : ∀ n, ∑ i ∈ Finset.range n, (if t ≤ i then F (i - t) else 0) =
      ∑ m ∈ Finset.range (n - t), F m := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases h : t ≤ n
      · rw [if_pos h, show n + 1 - t = (n - t) + 1 by omega, Finset.sum_range_succ]
      · rw [if_neg h, add_zero, show n + 1 - t = n - t by omega]
  rw [e]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro m hm; simp only [Finset.mem_range] at hm ⊢; omega
  · intro m _ _; exact hF m

/-- The vectors `(1 ⊗ A_t)(1 ⊗ C_u) ψ` for a family of coefficients `c k u`. -/
noncomputable def gammaV {K r : ℕ} (ψ : Fin r × Fin (K + 1) → ℂ) (G : ℝ) (c : ℕ → ℕ → ℝ)
    (t u : ℕ) (x : Fin r × ℕ) : ℂ :=
  if t ≤ x.2 then (gam G (x.2 - t) t : ℂ) *
    ∑ k : Fin (K + 1), (if (k : ℕ) = x.2 - t + u then ψ (x.1, k) * (c k u : ℂ) else 0)
  else 0

lemma sum_single_norm_sq {K : ℕ} (j : ℕ) (f : Fin (K + 1) → ℂ) :
    ‖∑ k : Fin (K + 1), (if (k : ℕ) = j then f k else 0)‖ ^ 2 =
      ∑ k : Fin (K + 1), (if (k : ℕ) = j then ‖f k‖ ^ 2 else 0) := by
  by_cases hj : j < K + 1
  · have e1 : ∑ k : Fin (K + 1), (if (k : ℕ) = j then f k else 0) = f ⟨j, hj⟩ := by
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro b _ hb; rw [if_neg]; intro h; exact hb (Fin.ext h)
      · simp
    have e2 : ∑ k : Fin (K + 1), (if (k : ℕ) = j then ‖f k‖ ^ 2 else 0) = ‖f ⟨j, hj⟩‖ ^ 2 := by
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro b _ hb; rw [if_neg]; intro h; exact hb (Fin.ext h)
      · simp
    rw [e1, e2]
  · have h0 : ∀ k : Fin (K + 1), ¬ (k : ℕ) = j := fun k h => hj (h ▸ k.2)
    simp [h0]

lemma gammaV_norm_sq {K r : ℕ} (ψ : Fin r × Fin (K + 1) → ℂ) (G : ℝ) (c : ℕ → ℕ → ℝ)
    (t u : ℕ) (p : Fin r) (i : ℕ) :
    ‖gammaV ψ G c t u (p, i)‖ ^ 2 = if t ≤ i then gam G (i - t) t ^ 2 *
      ∑ k : Fin (K + 1), (if (k : ℕ) = i - t + u then ‖ψ (p, k)‖ ^ 2 * c k u ^ 2 else 0) else 0 := by
  unfold gammaV
  split_ifs with h
  · rw [norm_mul, mul_pow, sum_single_norm_sq]
    congr 1
    · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · apply Finset.sum_congr rfl; intro k _
      split_ifs
      · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · rfl
  · simp


lemma sum_ind_le (n u k : ℕ) (X : ℝ) (hX : 0 ≤ X) :
    ∑ m ∈ Finset.range n, (if k = m + u then X else 0) ≤ X := by
  by_cases h : u ≤ k ∧ k - u < n
  · rw [Finset.sum_eq_single (k - u)]
    · rw [if_pos (by omega)]
    · intro m _ hm; rw [if_neg (by omega)]
    · intro hm; exact absurd (Finset.mem_range.mpr h.2) hm
  · rw [Finset.sum_eq_zero]
    · exact hX
    · intro m hm
      rw [Finset.mem_range] at hm
      rw [if_neg (by omega)]

lemma gamma_bound_up {K r : ℕ} (ψ : Fin r × Fin (K + 1) → ℂ) (G : ℝ) (hG : 1 ≤ G)
    (c : ℕ → ℕ → ℝ) (n u : ℕ) (p : Fin r) :
    ∑ t ∈ Finset.range n, ∑ i ∈ Finset.range n, ‖gammaV ψ G c t u (p, i)‖ ^ 2 ≤
      ∑ k : Fin (K + 1), ‖ψ (p, k)‖ ^ 2 * c k u ^ 2 := by
  set A : ℕ → ℝ := fun m => ∑ k : Fin (K + 1),
    (if (k : ℕ) = m + u then ‖ψ (p, k)‖ ^ 2 * c k u ^ 2 else 0) with hA
  have hA0 : ∀ m, 0 ≤ A m := by
    intro m; apply Finset.sum_nonneg; intro k _
    split_ifs
    · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    · exact le_rfl
  calc ∑ t ∈ Finset.range n, ∑ i ∈ Finset.range n, ‖gammaV ψ G c t u (p, i)‖ ^ 2
      = ∑ t ∈ Finset.range n, ∑ i ∈ Finset.range n,
          (if t ≤ i then gam G (i - t) t ^ 2 * A (i - t) else 0) := by
        apply Finset.sum_congr rfl; intro t _
        apply Finset.sum_congr rfl; intro i _
        rw [gammaV_norm_sq]
    _ ≤ ∑ t ∈ Finset.range n, ∑ m ∈ Finset.range n, gam G m t ^ 2 * A m := by
        apply Finset.sum_le_sum; intro t _
        exact reindex n t (fun m => gam G m t ^ 2 * A m)
          (fun m => mul_nonneg (sq_nonneg _) (hA0 m))
    _ = ∑ m ∈ Finset.range n, A m * ∑ t ∈ Finset.range n, gam G m t ^ 2 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro t _
        ring
    _ ≤ ∑ m ∈ Finset.range n, A m := by
        apply Finset.sum_le_sum; intro m _
        calc A m * ∑ t ∈ Finset.range n, gam G m t ^ 2 ≤ A m * 1 :=
              mul_le_mul_of_nonneg_left (gam_sq_partial G hG m n) (hA0 m)
          _ = A m := mul_one _
    _ = ∑ k : Fin (K + 1), ∑ m ∈ Finset.range n,
          (if (k : ℕ) = m + u then ‖ψ (p, k)‖ ^ 2 * c k u ^ 2 else 0) := by
        rw [hA]; simp only; rw [Finset.sum_comm]
    _ ≤ ∑ k : Fin (K + 1), ‖ψ (p, k)‖ ^ 2 * c k u ^ 2 := by
        apply Finset.sum_le_sum; intro k _
        exact sum_ind_le n u k _ (mul_nonneg (sq_nonneg _) (sq_nonneg _))

lemma gamma_bound {K r : ℕ} (ψ : Fin r × Fin (K + 1) → ℂ) (G : ℝ) (hG : 1 ≤ G)
    (c : ℕ → ℕ → ℝ) (s : Finset (Fin r × ℕ)) (n : ℕ) (hs : ∀ a ∈ s, a.2 < n) :
    ∑ t ∈ Finset.range n, ∑ u ∈ Finset.range (K + 1), ∑ a ∈ s, ‖gammaV ψ G c t u a‖ ^ 2 ≤
      ∑ x : Fin r × Fin (K + 1), ‖ψ x‖ ^ 2 * ∑ u ∈ Finset.range (K + 1), c x.2 u ^ 2 := by
  have hsub : s ⊆ (Finset.univ : Finset (Fin r)) ×ˢ Finset.range n := by
    intro a ha
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
    exact hs a ha
  calc ∑ t ∈ Finset.range n, ∑ u ∈ Finset.range (K + 1), ∑ a ∈ s, ‖gammaV ψ G c t u a‖ ^ 2
      ≤ ∑ t ∈ Finset.range n, ∑ u ∈ Finset.range (K + 1), ∑ p : Fin r,
          ∑ i ∈ Finset.range n, ‖gammaV ψ G c t u (p, i)‖ ^ 2 := by
        apply Finset.sum_le_sum; intro t _
        apply Finset.sum_le_sum; intro u _
        calc ∑ a ∈ s, ‖gammaV ψ G c t u a‖ ^ 2
            ≤ ∑ a ∈ (Finset.univ : Finset (Fin r)) ×ˢ Finset.range n, ‖gammaV ψ G c t u a‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
          _ = _ := Finset.sum_product _ _ _
    _ = ∑ u ∈ Finset.range (K + 1), ∑ p : Fin r, ∑ t ∈ Finset.range n,
          ∑ i ∈ Finset.range n, ‖gammaV ψ G c t u (p, i)‖ ^ 2 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro u _
        rw [Finset.sum_comm]
    _ ≤ ∑ u ∈ Finset.range (K + 1), ∑ p : Fin r, ∑ k : Fin (K + 1), ‖ψ (p, k)‖ ^ 2 * c k u ^ 2 := by
        apply Finset.sum_le_sum; intro u _
        apply Finset.sum_le_sum; intro p _
        exact gamma_bound_up ψ G hG c n u p
    _ = ∑ x : Fin r × Fin (K + 1), ‖ψ x‖ ^ 2 * ∑ u ∈ Finset.range (K + 1), c x.2 u ^ 2 := by
        rw [Finset.sum_comm, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro p _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.mul_sum]


lemma Qdiff {s : Type} [Fintype s] [DecidableEq s] (U : Matrix s s ℂ)
    (hU : U ∈ Matrix.unitaryGroup s ℂ) (v w : s → ℂ) :
    ‖∑ a, ∑ b, U a b * v b * conj (v a) - ∑ a, ∑ b, U a b * w b * conj (w a)‖ ≤
      Real.sqrt (∑ a, ‖v a - w a‖ ^ 2) *
        (Real.sqrt (∑ a, ‖v a‖ ^ 2) + Real.sqrt (∑ a, ‖w a‖ ^ 2)) := by
  have e : ∑ a, ∑ b, U a b * v b * conj (v a) - ∑ a, ∑ b, U a b * w b * conj (w a) =
      ∑ a, ∑ b, U a b * (v b - w b) * conj (v a) + ∑ a, ∑ b, U a b * w b * conj (v a - w a) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _
    rw [map_sub]; ring
  rw [e]
  calc ‖∑ a, ∑ b, U a b * (v b - w b) * conj (v a) + ∑ a, ∑ b, U a b * w b * conj (v a - w a)‖
      ≤ ‖∑ a, ∑ b, U a b * (v b - w b) * conj (v a)‖ +
          ‖∑ a, ∑ b, U a b * w b * conj (v a - w a)‖ := norm_add_le _ _
    _ ≤ Real.sqrt (∑ a, ‖v a - w a‖ ^ 2) * Real.sqrt (∑ a, ‖v a‖ ^ 2) +
          Real.sqrt (∑ a, ‖w a‖ ^ 2) * Real.sqrt (∑ a, ‖v a - w a‖ ^ 2) :=
        add_le_add (unitary_bound U hU (fun b => v b - w b) v)
          (unitary_bound U hU w (fun a => v a - w a))
    _ = _ := by ring

lemma beta_eq_gammaV {K r : ℕ} (ψ : Fin r × Fin (K + 1) → ℂ) (G T : ℝ) :
    beta ψ G T = gammaV ψ G (ell T) := rfl

lemma beta_sub {K r : ℕ} (ψ : Fin r × Fin (K + 1) → ℂ) (G T T0 : ℝ) (t u : ℕ)
    (x : Fin r × ℕ) :
    beta ψ G T t u x - beta ψ G T0 t u x =
      gammaV ψ G (fun k u => ell T k u - ell T0 k u) t u x := by
  simp only [beta, gammaV]
  split_ifs
  · rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro k _
    split_ifs
    · push_cast; ring
    · ring
  · ring

lemma ell_sq_sum (T : ℝ) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (K k : ℕ) (hk : k ≤ K) :
    ∑ u ∈ Finset.range (K + 1), ell T k u ^ 2 = 1 := by
  have hnn : ∀ u, 0 ≤ (k.choose u : ℝ) * T ^ (k - u) * (1 - T) ^ u := fun u =>
    mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hT0 _)) (pow_nonneg (by linarith) _)
  simp_rw [ell, Real.sq_sqrt (hnn _)]
  have hsplit : ∑ u ∈ Finset.range (K + 1), (k.choose u : ℝ) * T ^ (k - u) * (1 - T) ^ u =
      ∑ u ∈ Finset.range (k + 1), (k.choose u : ℝ) * T ^ (k - u) * (1 - T) ^ u := by
    symm
    apply Finset.sum_subset
    · intro u hu; simp only [Finset.mem_range] at hu ⊢; omega
    · intro u hu hu'
      simp only [Finset.mem_range] at hu hu'
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  have h := add_pow (1 - T) T k
  rw [show 1 - T + T = 1 by ring, one_pow] at h
  have h2 : ∑ u ∈ Finset.range (k + 1), (k.choose u : ℝ) * T ^ (k - u) * (1 - T) ^ u =
      ∑ m ∈ Finset.range (k + 1), (1 - T) ^ m * T ^ (k - m) * (k.choose m : ℝ) :=
    Finset.sum_congr rfl (fun u _ => by ring)
  rw [hsplit, h2, ← h]


/-! ### Elementary estimates -/

lemma pow_lip (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (n : ℕ) :
    |x ^ n - y ^ n| ≤ n * |x - y| := by
  have h := abs_pow_sub_pow_le (a := x) (b := y) (n := n)
  have hm : max |x| |y| ^ (n - 1) ≤ 1 := by
    apply pow_le_one₀ (le_max_of_le_left (abs_nonneg _))
    apply max_le
    · rw [abs_of_nonneg hx0]; exact hx1
    · rw [abs_of_nonneg hy0]; exact hy1
  calc |x ^ n - y ^ n| ≤ |x - y| * n * max |x| |y| ^ (n - 1) := h
    _ ≤ |x - y| * n * 1 := by gcongr
    _ = n * |x - y| := by ring

lemma prod_lip (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (i j : ℕ) :
    |x ^ i * (1 - x) ^ j - y ^ i * (1 - y) ^ j| ≤ (i + j) * |x - y| := by
  have e : x ^ i * (1 - x) ^ j - y ^ i * (1 - y) ^ j =
      (x ^ i - y ^ i) * (1 - x) ^ j + y ^ i * ((1 - x) ^ j - (1 - y) ^ j) := by ring
  rw [e]
  have h1 := pow_lip x y hx0 hx1 hy0 hy1 i
  have h2 := pow_lip (1 - x) (1 - y) (by linarith) (by linarith) (by linarith) (by linarith) j
  rw [show (1 - x) - (1 - y) = -(x - y) by ring, abs_neg] at h2
  have hb1 : |(1 - x) ^ j| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg (by linarith) _)]; exact pow_le_one₀ (by linarith) (by linarith)
  have hb2 : |y ^ i| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg hy0 _)]; exact pow_le_one₀ hy0 hy1
  calc |(x ^ i - y ^ i) * (1 - x) ^ j + y ^ i * ((1 - x) ^ j - (1 - y) ^ j)|
      ≤ |(x ^ i - y ^ i) * (1 - x) ^ j| + |y ^ i * ((1 - x) ^ j - (1 - y) ^ j)| := abs_add_le _ _
    _ = |x ^ i - y ^ i| * |(1 - x) ^ j| + |y ^ i| * |(1 - x) ^ j - (1 - y) ^ j| := by
        rw [abs_mul, abs_mul]
    _ ≤ (i * |x - y|) * 1 + 1 * (j * |x - y|) := by
        gcongr
    _ = (i + j) * |x - y| := by ring

lemma sqrt_add_le' (b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt (b + c) ≤ Real.sqrt b + Real.sqrt c := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt hb, Real.sq_sqrt hc, Real.sqrt_nonneg b, Real.sqrt_nonneg c,
    mul_nonneg (Real.sqrt_nonneg b) (Real.sqrt_nonneg c)]

lemma sqrt_sub_sqrt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  rw [abs_sub_le_iff]
  constructor
  · have : Real.sqrt a ≤ Real.sqrt b + Real.sqrt |a - b| :=
      (Real.sqrt_le_sqrt (by cases abs_cases (a - b) <;> linarith)).trans
        (sqrt_add_le' b |a - b| hb (abs_nonneg _))
    linarith
  · have : Real.sqrt b ≤ Real.sqrt a + Real.sqrt |a - b| :=
      (Real.sqrt_le_sqrt (by cases abs_cases (a - b) <;> linarith)).trans
        (sqrt_add_le' a |a - b| ha (abs_nonneg _))
    linarith

lemma ell_lip (T T0 : ℝ) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (h00 : 0 ≤ T0) (h01 : T0 ≤ 1)
    (K k u : ℕ) (hk : k ≤ K) :
    |ell T k u - ell T0 k u| ≤ Real.sqrt (2 ^ K * K * |T - T0|) := by
  unfold ell
  have hnn : ∀ S : ℝ, 0 ≤ S → S ≤ 1 → 0 ≤ (k.choose u : ℝ) * S ^ (k - u) * (1 - S) ^ u :=
    fun S h0 h1 => mul_nonneg (mul_nonneg (by positivity) (pow_nonneg h0 _))
      (pow_nonneg (by linarith) _)
  apply (sqrt_sub_sqrt _ _ (hnn T hT0 hT1) (hnn T0 h00 h01)).trans
  apply Real.sqrt_le_sqrt
  by_cases hu : u ≤ k
  · have e : (k.choose u : ℝ) * T ^ (k - u) * (1 - T) ^ u -
        (k.choose u : ℝ) * T0 ^ (k - u) * (1 - T0) ^ u =
        (k.choose u : ℝ) * (T ^ (k - u) * (1 - T) ^ u - T0 ^ (k - u) * (1 - T0) ^ u) := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k.choose u)]
    have h1 := prod_lip T T0 hT0 hT1 h00 h01 (k - u) u
    have h2 : ((k - u : ℕ) : ℝ) + u = k := by rw [Nat.cast_sub hu]; ring
    rw [h2] at h1
    have h3 : (k.choose u : ℝ) ≤ 2 ^ K := by
      have := Nat.choose_le_two_pow k u
      have h4 : (2 : ℝ) ^ k ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hk
      calc (k.choose u : ℝ) ≤ (2 ^ k : ℕ) := by exact_mod_cast this
        _ = (2 : ℝ) ^ k := by push_cast; ring
        _ ≤ 2 ^ K := h4
    have h5 : (k : ℝ) ≤ K := by exact_mod_cast hk
    calc (k.choose u : ℝ) * |T ^ (k - u) * (1 - T) ^ u - T0 ^ (k - u) * (1 - T0) ^ u|
        ≤ 2 ^ K * (k * |T - T0|) := by
          apply mul_le_mul h3 h1 (abs_nonneg _) (by positivity)
      _ ≤ 2 ^ K * (K * |T - T0|) := by gcongr
      _ = 2 ^ K * K * |T - T0| := by ring
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero, zero_mul, sub_self, abs_zero]
    positivity


/-! ### The bound on one finite compression -/

lemma cs3 {ι : Type} (I : Finset ι) (X Y Z : ι → ℝ) :
    ∑ i ∈ I, X i * (Y i + Z i) ≤
      Real.sqrt (∑ i ∈ I, X i ^ 2) * (Real.sqrt (∑ i ∈ I, Y i ^ 2) + Real.sqrt (∑ i ∈ I, Z i ^ 2)) := by
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add (Real.sum_mul_le_sqrt_mul_sqrt I X Y) (Real.sum_mul_le_sqrt_mul_sqrt I X Z)

lemma beta_sq_bound {K r : ℕ} (ψ : Fin r × Fin (K + 1) → ℂ) (hψ : IsUnitVec ψ) (G : ℝ)
    (hG : 1 ≤ G) (T : ℝ) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (s : Finset (Fin r × ℕ)) (n : ℕ)
    (hs : ∀ a ∈ s, a.2 < n) :
    ∑ t ∈ Finset.range n, ∑ u ∈ Finset.range (K + 1), ∑ a ∈ s, ‖beta ψ G T t u a‖ ^ 2 ≤ 1 := by
  rw [beta_eq_gammaV]
  apply (gamma_bound ψ G hG (ell T) s n hs).trans
  have e : ∀ x : Fin r × Fin (K + 1),
      ‖ψ x‖ ^ 2 * ∑ u ∈ Finset.range (K + 1), ell T x.2 u ^ 2 = ‖ψ x‖ ^ 2 := by
    intro x
    rw [ell_sq_sum T hT0 hT1 K x.2 (Nat.lt_succ_iff.mp x.2.2), mul_one]
  rw [Finset.sum_congr rfl (fun x _ => e x)]
  exact hψ.le

lemma diff_sq_bound {K r : ℕ} (ψ : Fin r × Fin (K + 1) → ℂ) (hψ : IsUnitVec ψ) (G : ℝ)
    (hG : 1 ≤ G) (T T0 : ℝ) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (h00 : 0 ≤ T0) (h01 : T0 ≤ 1)
    (s : Finset (Fin r × ℕ)) (n : ℕ) (hs : ∀ a ∈ s, a.2 < n) :
    ∑ t ∈ Finset.range n, ∑ u ∈ Finset.range (K + 1), ∑ a ∈ s,
      ‖beta ψ G T t u a - beta ψ G T0 t u a‖ ^ 2 ≤ (K + 1) * (2 ^ K * K * |T - T0|) := by
  simp_rw [beta_sub]
  apply (gamma_bound ψ G hG (fun k u => ell T k u - ell T0 k u) s n hs).trans
  have hc : ∀ (k u : ℕ), k ≤ K → (ell T k u - ell T0 k u) ^ 2 ≤ 2 ^ K * K * |T - T0| := by
    intro k u hk
    have h := ell_lip T T0 hT0 hT1 h00 h01 K k u hk
    have h2 : 0 ≤ (2 : ℝ) ^ K * K * |T - T0| := by positivity
    calc (ell T k u - ell T0 k u) ^ 2 = |ell T k u - ell T0 k u| ^ 2 := (sq_abs _).symm
      _ ≤ Real.sqrt (2 ^ K * K * |T - T0|) ^ 2 := by gcongr
      _ = 2 ^ K * K * |T - T0| := Real.sq_sqrt h2
  have e : ∀ x : Fin r × Fin (K + 1),
      ‖ψ x‖ ^ 2 * ∑ u ∈ Finset.range (K + 1), (ell T x.2 u - ell T0 x.2 u) ^ 2 ≤
        ‖ψ x‖ ^ 2 * ((K + 1) * (2 ^ K * K * |T - T0|)) := by
    intro x
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    calc ∑ u ∈ Finset.range (K + 1), (ell T x.2 u - ell T0 x.2 u) ^ 2
        ≤ ∑ u ∈ Finset.range (K + 1), (2 ^ K * K * |T - T0|) :=
          Finset.sum_le_sum (fun u _ => hc x.2 u (Nat.lt_succ_iff.mp x.2.2))
      _ = (K + 1) * (2 ^ K * K * |T - T0|) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  calc ∑ x : Fin r × Fin (K + 1),
        ‖ψ x‖ ^ 2 * ∑ u ∈ Finset.range (K + 1), (ell T x.2 u - ell T0 x.2 u) ^ 2
      ≤ ∑ x : Fin r × Fin (K + 1), ‖ψ x‖ ^ 2 * ((K + 1) * (2 ^ K * K * |T - T0|)) :=
        Finset.sum_le_sum (fun x _ => e x)
    _ = (K + 1) * (2 ^ K * K * |T - T0|) := by
        rw [← Finset.sum_mul]; unfold IsUnitVec at hψ; rw [hψ, one_mul]

lemma compress_bound {K r : ℕ} (ψ : Fin r × Fin (K + 1) → ℂ) (hψ : IsUnitVec ψ) (G : ℝ)
    (hG : 1 ≤ G) (T T0 : ℝ) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (h00 : 0 ≤ T0) (h01 : T0 ≤ 1)
    (s : Finset (Fin r × ℕ)) [DecidableEq s] (U : Matrix s s ℂ)
    (hU : U ∈ Matrix.unitaryGroup s ℂ) :
    ‖(U * compress s (ampliate (cutFock K (fun Y => amplifier G (pureLoss T Y))) (pureState ψ) -
        ampliate (cutFock K (fun Y => amplifier G (pureLoss T0 Y))) (pureState ψ))).trace‖ ≤
      2 * Real.sqrt ((K + 1) * (2 ^ K * K * |T - T0|)) := by
  set n := s.sup (fun a => a.2) + 1 with hn
  have hs : ∀ a ∈ s, a.2 < n := fun a ha =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun a : Fin r × ℕ => a.2) ha)
  set bT := beta ψ G T with hbT
  set b0 := beta ψ G T0 with hb0
  have htr : (U * compress s (ampliate (cutFock K (fun Y => amplifier G (pureLoss T Y)))
        (pureState ψ) - ampliate (cutFock K (fun Y => amplifier G (pureLoss T0 Y)))
        (pureState ψ))).trace =
      ∑ t ∈ Finset.range n, ∑ u ∈ Finset.range (K + 1),
        (∑ a : s, ∑ b : s, U a b * bT t u b * conj (bT t u a) -
          ∑ a : s, ∑ b : s, U a b * b0 t u b * conj (b0 t u a)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, compress, Matrix.sub_apply]
    have e1 : ∀ a b : s,
        U a b * (ampliate (cutFock K (fun Y => amplifier G (pureLoss T Y))) (pureState ψ) b a -
          ampliate (cutFock K (fun Y => amplifier G (pureLoss T0 Y))) (pureState ψ) b a) =
        ∑ t ∈ Finset.range n, ∑ u ∈ Finset.range (K + 1),
          (U a b * bT t u b * conj (bT t u a) - U a b * b0 t u b * conj (b0 t u a)) := by
      intro a b
      rw [ampliate_entry ψ G T b a n (hs b b.2), ampliate_entry ψ G T0 b a n (hs b b.2),
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro t _
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u _
      ring
    simp_rw [e1]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset s)) (t := Finset.range n)]
    apply Finset.sum_congr rfl; intro t _
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset s)) (t := Finset.range (K + 1))]
    apply Finset.sum_congr rfl; intro u _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [← Finset.sum_sub_distrib]
  rw [htr]
  set X : ℕ × ℕ → ℝ := fun p => Real.sqrt (∑ a : s, ‖bT p.1 p.2 a - b0 p.1 p.2 a‖ ^ 2) with hX
  set Y : ℕ × ℕ → ℝ := fun p => Real.sqrt (∑ a : s, ‖bT p.1 p.2 a‖ ^ 2) with hY
  set Z : ℕ × ℕ → ℝ := fun p => Real.sqrt (∑ a : s, ‖b0 p.1 p.2 a‖ ^ 2) with hZ
  have hcoe : ∀ f : Fin r × ℕ → ℝ, ∑ a : s, f a = ∑ a ∈ s, f a := fun f => Finset.sum_coe_sort s f
  have hXs : ∑ p ∈ Finset.range n ×ˢ Finset.range (K + 1), X p ^ 2 ≤
      (K + 1) * (2 ^ K * K * |T - T0|) := by
    rw [Finset.sum_product]
    try simp only [hX]
    simp_rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    rw [Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun u _ =>
      Finset.sum_coe_sort s (fun a => ‖bT t u a - b0 t u a‖ ^ 2)))]
    exact diff_sq_bound ψ hψ G hG T T0 hT0 hT1 h00 h01 s n hs
  have hYs : ∑ p ∈ Finset.range n ×ˢ Finset.range (K + 1), Y p ^ 2 ≤ 1 := by
    rw [Finset.sum_product]
    try simp only [hY]
    simp_rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    rw [Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun u _ =>
      Finset.sum_coe_sort s (fun a => ‖bT t u a‖ ^ 2)))]
    exact beta_sq_bound ψ hψ G hG T hT0 hT1 s n hs
  have hZs : ∑ p ∈ Finset.range n ×ˢ Finset.range (K + 1), Z p ^ 2 ≤ 1 := by
    rw [Finset.sum_product]
    try simp only [hZ]
    simp_rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    rw [Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun u _ =>
      Finset.sum_coe_sort s (fun a => ‖b0 t u a‖ ^ 2)))]
    exact beta_sq_bound ψ hψ G hG T0 h00 h01 s n hs
  calc ‖∑ t ∈ Finset.range n, ∑ u ∈ Finset.range (K + 1),
        (∑ a : s, ∑ b : s, U a b * bT t u b * conj (bT t u a) -
          ∑ a : s, ∑ b : s, U a b * b0 t u b * conj (b0 t u a))‖
      ≤ ∑ t ∈ Finset.range n, ∑ u ∈ Finset.range (K + 1),
          ‖∑ a : s, ∑ b : s, U a b * bT t u b * conj (bT t u a) -
            ∑ a : s, ∑ b : s, U a b * b0 t u b * conj (b0 t u a)‖ := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum; intro t _
        exact norm_sum_le _ _
    _ ≤ ∑ t ∈ Finset.range n, ∑ u ∈ Finset.range (K + 1), X (t, u) * (Y (t, u) + Z (t, u)) := by
        apply Finset.sum_le_sum; intro t _
        apply Finset.sum_le_sum; intro u _
        exact Qdiff U hU (fun a => bT t u a) (fun a => b0 t u a)
    _ = ∑ p ∈ Finset.range n ×ˢ Finset.range (K + 1), X p * (Y p + Z p) :=
        (Finset.sum_product (Finset.range n) (Finset.range (K + 1))
          (fun p => X p * (Y p + Z p))).symm
    _ ≤ Real.sqrt (∑ p ∈ Finset.range n ×ˢ Finset.range (K + 1), X p ^ 2) *
          (Real.sqrt (∑ p ∈ Finset.range n ×ˢ Finset.range (K + 1), Y p ^ 2) +
            Real.sqrt (∑ p ∈ Finset.range n ×ˢ Finset.range (K + 1), Z p ^ 2)) := cs3 _ _ _ _
    _ ≤ Real.sqrt ((K + 1) * (2 ^ K * K * |T - T0|)) * (1 + 1) := by
        gcongr
        · rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hYs
        · rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hZs
    _ = 2 * Real.sqrt ((K + 1) * (2 ^ K * K * |T - T0|)) := by ring

end W64IV5

open W64IV5 in
theorem solution (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) (K : ℕ) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ M N : ℕ, N ≤ M → |(N : ℝ) / M - η| ≤ Real.sqrt (2 * Real.logb 2 M / M) →
        ∀ (r : ℕ) (ψ : Fin r × Fin (K + 1) → ℂ), IsUnitVec ψ →
          traceNorm (ampliate (cutFock K (attOf η ((N : ℝ) / M))) (pureState ψ) -
              ampliate (cutFock K (thermalAtt η)) (pureState ψ)) ≤
            ENNReal.ofReal (ε M) := by
  refine ⟨fun M => 2 * Real.sqrt ((K + 1) * (2 ^ K * K * Real.sqrt (2 * Real.logb 2 M / M))),
    ?_, ?_⟩
  · have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simpa using this
    have hnat : Tendsto (fun M : ℕ => Real.log (M : ℝ) / (M : ℝ)) atTop (𝓝 0) :=
      hlog.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun M : ℕ => 2 * Real.logb 2 (M : ℝ) / (M : ℝ)) atTop (𝓝 0) := by
      have e : (fun M : ℕ => 2 * Real.logb 2 (M : ℝ) / (M : ℝ)) =
          fun M : ℕ => (2 / Real.log 2) * (Real.log (M : ℝ) / (M : ℝ)) := by
        funext M; rw [Real.logb]; ring
      rw [e]
      simpa using hnat.const_mul (2 / Real.log 2)
    have hc : Continuous (fun x : ℝ => 2 * Real.sqrt ((K + 1) * (2 ^ K * K * Real.sqrt x))) := by
      fun_prop
    have hlim : (2 * Real.sqrt ((K + 1) * (2 ^ K * K * Real.sqrt 0)) : ℝ) = 0 := by simp
    have := (hc.tendsto 0).comp h2
    rw [hlim] at this
    exact this
  · intro M N hNM hq r ψ hψ
    set G : ℝ := (1 + η) / (2 * η) with hGdef
    set T : ℝ := 2 * η / (1 + η) * ((N : ℝ) / M) with hTdef
    set T0 : ℝ := 2 * η ^ 2 / (1 + η) with hT0def
    have hatt : attOf η ((N : ℝ) / M) = fun Y => amplifier G (pureLoss T Y) := rfl
    have hth : thermalAtt η = fun Y => amplifier G (pureLoss T0 Y) := rfl
    have hG : 1 ≤ G := by rw [hGdef, le_div_iff₀ (by positivity)]; linarith
    have hc0 : 0 < 2 * η / (1 + η) := by positivity
    have hc1 : 2 * η / (1 + η) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hq0 : 0 ≤ (N : ℝ) / M := by positivity
    have hq1 : (N : ℝ) / M ≤ 1 := by
      rcases Nat.eq_zero_or_pos M with hM | hM
      · subst hM; simp
      · rw [div_le_one (by exact_mod_cast hM)]; exact_mod_cast hNM
    have hT0 : 0 ≤ T := by positivity
    have hT1 : T ≤ 1 := by
      calc T ≤ 1 * 1 := by rw [hTdef]; exact mul_le_mul hc1 hq1 hq0 zero_le_one
        _ = 1 := by ring
    have h00 : 0 ≤ T0 := by positivity
    have h01 : T0 ≤ 1 := by
      rw [hT0def, div_le_one (by positivity)]; nlinarith
    have hdiff : |T - T0| ≤ Real.sqrt (2 * Real.logb 2 M / M) := by
      have e : T - T0 = 2 * η / (1 + η) * ((N : ℝ) / M - η) := by
        rw [hTdef, hT0def]; field_simp
      rw [e, abs_mul, abs_of_pos hc0]
      calc 2 * η / (1 + η) * |(N : ℝ) / M - η| ≤ 1 * |(N : ℝ) / M - η| :=
            mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
        _ = |(N : ℝ) / M - η| := one_mul _
        _ ≤ _ := hq
    rw [hatt, hth]
    unfold traceNorm
    apply iSup_le
    intro s
    unfold finTraceNorm
    apply iSup₂_le
    intro U hU
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    apply (@compress_bound K r ψ hψ G hG T T0 hT0 hT1 h00 h01 s
      (fun a b => @Subtype.instDecidableEq _ _ (fun a b => Classical.propDecidable (a = b)) a b)
      U hU).trans
    show 2 * Real.sqrt ((K + 1) * (2 ^ K * K * |T - T0|)) ≤
      2 * Real.sqrt ((K + 1) * (2 ^ K * K * Real.sqrt (2 * Real.logb 2 M / M)))
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left hdiff (by positivity)
