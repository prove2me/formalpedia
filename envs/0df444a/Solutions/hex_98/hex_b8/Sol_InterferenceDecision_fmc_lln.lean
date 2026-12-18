-- Prove2me | solution 1 for InterferenceDecision.fmc_lln
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:32:34.247804+00:00
-- url     : https://prove2.me/submissions/9a00629f-6a2e-4f30-8dfe-7cb16e1575ad

import Mathlib
import Definitions.hex_f1.hex_b6.Def_InterferenceDecision_Basic
import Definitions.hex_ce.hex_9e.Def_InterferenceDecision_FiniteChain

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace LLNp

open InterferenceDecision Matrix

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- the path weight of a Markov chain with initial vector `μ` and kernel `T` -/
noncomputable def pw (T : Matrix S S ℝ) (μ : S → ℝ) (n : ℕ) (s : Fin n → S) : ℝ :=
  (if h : 0 < n then μ (s ⟨0, h⟩) else 1) *
    ∏ i : Fin n, if h : (i : ℕ) + 1 < n then T (s i) (s ⟨i + 1, h⟩) else 1

lemma cons_mk_succ {n : ℕ} (x : S) (s : Fin n → S) (k : ℕ) (h : k + 1 < n + 1) :
    (Fin.cons x s : Fin (n + 1) → S) ⟨k + 1, h⟩ = s ⟨k, by omega⟩ := by
  have : (⟨k + 1, h⟩ : Fin (n + 1)) = Fin.succ ⟨k, by omega⟩ := rfl
  rw [this, Fin.cons_succ]

lemma pw_cons (T : Matrix S S ℝ) (μ : S → ℝ) (n : ℕ) (x : S) (s : Fin n → S) :
    pw T μ (n + 1) (Fin.cons x s) = μ x * pw T (T x) n s := by
  unfold pw
  rw [Fin.prod_univ_succ]
  simp only [Nat.zero_lt_succ, dif_pos]
  have h0 : (Fin.cons x s : Fin (n + 1) → S) ⟨0, Nat.zero_lt_succ n⟩ = x := rfl
  rw [h0]
  have hsucc : ∀ i : Fin n,
      (if h : ((Fin.succ i : Fin (n + 1)) : ℕ) + 1 < n + 1 then
        T ((Fin.cons x s : Fin (n + 1) → S) (Fin.succ i))
          ((Fin.cons x s : Fin (n + 1) → S) ⟨(Fin.succ i : ℕ) + 1, h⟩) else 1) =
      (if h : (i : ℕ) + 1 < n then T (s i) (s ⟨i + 1, h⟩) else 1) := by
    intro i
    by_cases h : (i : ℕ) + 1 < n
    · have h' : ((Fin.succ i : Fin (n + 1)) : ℕ) + 1 < n + 1 := by simp; omega
      rw [dif_pos h', dif_pos h, Fin.cons_succ]
      try congr 1
      try exact cons_mk_succ x s (i + 1) (by simpa using h')
    · have h' : ¬ (((Fin.succ i : Fin (n + 1)) : ℕ) + 1 < n + 1) := by simp; omega
      rw [dif_neg h', dif_neg h]
  simp_rw [hsucc]
  by_cases hn : 0 < n
  · have h1 : ((0 : Fin (n + 1)) : ℕ) + 1 < n + 1 := by simp; omega
    rw [dif_pos h1, dif_pos hn]
    have : (Fin.cons x s : Fin (n + 1) → S) ⟨(0 : Fin (n + 1)) + 1, h1⟩ = s ⟨0, hn⟩ :=
      cons_mk_succ x s 0 h1
    rw [this]
    have h00 : (Fin.cons x s : Fin (n + 1) → S) 0 = x := rfl
    rw [h00]
    try ring
  · have h1 : ¬ (((0 : Fin (n + 1)) : ℕ) + 1 < n + 1) := by simp; omega
    rw [dif_neg h1, dif_neg hn]
    try ring

lemma sum_cons {n : ℕ} (F : (Fin (n + 1) → S) → ℝ) :
    ∑ s, F s = ∑ x, ∑ s' : Fin n → S, F (Fin.cons x s') := by
  rw [← (Fin.consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type]
  rfl

/-- expectation under the path law -/
noncomputable def E (T : Matrix S S ℝ) (μ : S → ℝ) (n : ℕ) (F : (Fin n → S) → ℝ) : ℝ :=
  ∑ s, pw T μ n s * F s

lemma E_succ (T : Matrix S S ℝ) (μ : S → ℝ) (n : ℕ) (F : (Fin (n + 1) → S) → ℝ) :
    E T μ (n + 1) F = ∑ x, μ x * E T (T x) n (fun s => F (Fin.cons x s)) := by
  unfold E
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [pw_cons]; ring

lemma E_zero (T : Matrix S S ℝ) (μ : S → ℝ) (F : (Fin 0 → S) → ℝ) :
    E T μ 0 F = F Fin.elim0 := by
  unfold E pw
  rw [Fintype.sum_unique]
  simp only [lt_irrefl, dif_neg, not_false_eq_true, Finset.univ_eq_empty, Finset.prod_empty,
    mul_one, one_mul]
  exact congrArg F (Subsingleton.elim _ _)

lemma E_one (T : Matrix S S ℝ) (hT : IsStochastic T) (n : ℕ) (μ : S → ℝ) (hμ : ∑ x, μ x = 1) :
    E T μ n (fun _ => 1) = 1 := by
  induction n generalizing μ with
  | zero => rw [E_zero]
  | succ n ih =>
    rw [E_succ]
    have h1 : ∀ x, E T (T x) n (fun _ => 1) = 1 := fun x => ih (T x) (hT.2 x)
    simp only [h1, mul_one, hμ]

lemma pw_nonneg (T : Matrix S S ℝ) (hT : IsStochastic T) (n : ℕ) (μ : S → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (s : Fin n → S) : 0 ≤ pw T μ n s := by
  unfold pw
  apply mul_nonneg
  · split_ifs
    · exact hμ _
    · exact zero_le_one
  · apply Finset.prod_nonneg
    intro i _
    split_ifs
    · exact hT.1 _ _
    · exact zero_le_one

lemma E_add (T : Matrix S S ℝ) (μ : S → ℝ) (n : ℕ) (F G : (Fin n → S) → ℝ) :
    E T μ n (fun s => F s + G s) = E T μ n F + E T μ n G := by
  unfold E; rw [← Finset.sum_add_distrib]; congr 1; funext s; ring

lemma E_smul (T : Matrix S S ℝ) (μ : S → ℝ) (n : ℕ) (c : ℝ) (F : (Fin n → S) → ℝ) :
    E T μ n (fun s => c * F s) = c * E T μ n F := by
  unfold E; rw [Finset.mul_sum]; congr 1; funext s; ring

lemma E_const (T : Matrix S S ℝ) (hT : IsStochastic T) (μ : S → ℝ) (hμ : ∑ x, μ x = 1) (n : ℕ)
    (c : ℝ) : E T μ n (fun _ => c) = c := by
  have := E_smul T μ n c (fun _ => 1)
  rw [E_one T hT n μ hμ] at this
  simpa using this

/-! Doeblin contraction -/

lemma step_bounds (T : Matrix S S ℝ) (hT : IsStochastic T) (s₀ : S) (δ : ℝ)
    (hD : ∀ s, δ ≤ T s s₀) (h : S → ℝ) (L U : ℝ) (hL : ∀ b, L ≤ h b) (hU : ∀ b, h b ≤ U) (a : S) :
    δ * h s₀ + (1 - δ) * L ≤ (T *ᵥ h) a ∧ (T *ᵥ h) a ≤ δ * h s₀ + (1 - δ) * U := by
  -- T a b = δ [b = s₀] + r b with r ≥ 0, ∑ r = 1 - δ
  set r : S → ℝ := fun b => T a b - if b = s₀ then δ else 0 with hr
  have hr0 : ∀ b, 0 ≤ r b := by
    intro b; simp only [hr]
    split_ifs with hb
    · subst hb; linarith [hD a]
    · simp [hT.1 a b]
  have hrs : ∑ b, r b = 1 - δ := by
    simp only [hr, Finset.sum_sub_distrib, hT.2 a, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hmv : (T *ᵥ h) a = δ * h s₀ + ∑ b, r b * h b := by
    simp only [Matrix.mulVec, dotProduct, hr, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  rw [hmv]
  constructor
  · have : ∑ b, r b * L ≤ ∑ b, r b * h b :=
      Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hL b) (hr0 b))
    rw [← Finset.sum_mul, hrs] at this
    linarith
  · have : ∑ b, r b * h b ≤ ∑ b, r b * U :=
      Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hU b) (hr0 b))
    rw [← Finset.sum_mul, hrs] at this
    linarith

lemma iter_bounds (T : Matrix S S ℝ) (hT : IsStochastic T) (s₀ : S) (δ : ℝ) (hδ1 : δ ≤ 1)
    (hD : ∀ s, δ ≤ T s s₀) (g : S → ℝ) (L U : ℝ) (hL : ∀ b, L ≤ g b) (hU : ∀ b, g b ≤ U) (k : ℕ) :
    ∃ L' U', U' - L' ≤ (1 - δ) ^ k * (U - L) ∧ ∀ b, L' ≤ ((T ^ k) *ᵥ g) b ∧ ((T ^ k) *ᵥ g) b ≤ U' := by
  induction k with
  | zero => exact ⟨L, U, by simp, fun b => by simp [hL b, hU b]⟩
  | succ k ih =>
    obtain ⟨L', U', hLU, hb⟩ := ih
    refine ⟨δ * ((T ^ k) *ᵥ g) s₀ + (1 - δ) * L', δ * ((T ^ k) *ᵥ g) s₀ + (1 - δ) * U', ?_, ?_⟩
    · have h1 : 0 ≤ 1 - δ := by linarith
      calc δ * ((T ^ k) *ᵥ g) s₀ + (1 - δ) * U' - (δ * ((T ^ k) *ᵥ g) s₀ + (1 - δ) * L')
          = (1 - δ) * (U' - L') := by ring
        _ ≤ (1 - δ) * ((1 - δ) ^ k * (U - L)) := mul_le_mul_of_nonneg_left hLU h1
        _ = (1 - δ) ^ (k + 1) * (U - L) := by ring
    · intro b
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact step_bounds T hT s₀ δ hD _ L' U' (fun c => (hb c).1) (fun c => (hb c).2) b

lemma stat_mulVec (T : Matrix S S ℝ) (φ : S → ℝ) (hφ : IsStationaryDist T φ) (h : S → ℝ) :
    ∑ x, φ x * (T *ᵥ h) x = ∑ x, φ x * h x := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [← hφ.2.2 y, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

lemma stat_pow (T : Matrix S S ℝ) (φ : S → ℝ) (hφ : IsStationaryDist T φ) (h : S → ℝ) (k : ℕ) :
    ∑ x, φ x * ((T ^ k) *ᵥ h) x = ∑ x, φ x * h x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, stat_mulVec T φ hφ, ih]

lemma decay (T : Matrix S S ℝ) (hT : IsStochastic T) (s₀ : S) (δ : ℝ) (hδ1 : δ ≤ 1)
    (hD : ∀ s, δ ≤ T s s₀) (φ : S → ℝ) (hφ : IsStationaryDist T φ) (g : S → ℝ)
    (hg : ∑ x, φ x * g x = 0) (B : ℝ) (hB : ∀ b, |g b| ≤ B) (k : ℕ) (a : S) :
    |((T ^ k) *ᵥ g) a| ≤ (1 - δ) ^ k * (2 * B) := by
  obtain ⟨L', U', hLU, hb⟩ := iter_bounds T hT s₀ δ hδ1 hD g (-B) B
    (fun b => by linarith [neg_abs_le (g b), hB b]) (fun b => (le_abs_self _).trans (hB b)) k
  have hsum := stat_pow T φ hφ g k
  rw [hg] at hsum
  have hL0 : L' ≤ 0 := by
    have : ∑ x, φ x * L' ≤ ∑ x, φ x * ((T ^ k) *ᵥ g) x :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hb x).1 (hφ.1 x))
    rw [← Finset.sum_mul, hφ.2.1, hsum] at this; linarith
  have hU0 : 0 ≤ U' := by
    have : ∑ x, φ x * ((T ^ k) *ᵥ g) x ≤ ∑ x, φ x * U' :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hb x).2 (hφ.1 x))
    rw [← Finset.sum_mul, hφ.2.1, hsum] at this; linarith
  have : U' - L' ≤ (1 - δ) ^ k * (2 * B) := by
    have := hLU; ring_nf at this ⊢; linarith
  rw [abs_le]
  constructor <;> linarith [(hb a).1, (hb a).2]

/-- partial sums along the path -/
noncomputable def Ssum (g : S → ℝ) (n : ℕ) (s : Fin n → S) : ℝ := ∑ i, g (s i)

lemma Ssum_cons (g : S → ℝ) (n : ℕ) (x : S) (s : Fin n → S) :
    Ssum g (n + 1) (Fin.cons x s) = g x + Ssum g n s := by
  unfold Ssum; rw [Fin.sum_univ_succ]; simp

/-- h_n = ∑_{k<n} T^k g -/
noncomputable def hsum (T : Matrix S S ℝ) (g : S → ℝ) (n : ℕ) : S → ℝ :=
  ∑ k ∈ Finset.range n, (T ^ k) *ᵥ g

lemma hsum_succ (T : Matrix S S ℝ) (g : S → ℝ) (n : ℕ) :
    hsum T g (n + 1) = g + T *ᵥ hsum T g n := by
  unfold hsum
  rw [Finset.sum_range_succ', Matrix.mulVec_sum]
  simp only [pow_zero, Matrix.one_mulVec, pow_succ', ← Matrix.mulVec_mulVec]
  abel

lemma E_Ssum (T : Matrix S S ℝ) (hT : IsStochastic T) (g : S → ℝ) (n : ℕ) (μ : S → ℝ) :
    E T μ n (Ssum g n) = ∑ x, μ x * hsum T g n x := by
  induction n generalizing μ with
  | zero => rw [E_zero]; simp [Ssum, hsum]
  | succ n ih =>
    rw [E_succ]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp_rw [Ssum_cons]
    rw [E_add, E_const T hT (T x) (hT.2 x), ih, hsum_succ]
    simp [Matrix.mulVec, dotProduct]

lemma hsum_bound (T : Matrix S S ℝ) (hT : IsStochastic T) (s₀ : S) (δ : ℝ) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hD : ∀ s, δ ≤ T s s₀) (φ : S → ℝ) (hφ : IsStationaryDist T φ) (g : S → ℝ)
    (hg : ∑ x, φ x * g x = 0) (B : ℝ) (hB : ∀ b, |g b| ≤ B) (n : ℕ) (a : S) :
    |hsum T g n a| ≤ 2 * B / δ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB s₀)
  unfold hsum
  rw [Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ Finset.range n, |((T ^ k) *ᵥ g) a| ≤ ∑ k ∈ Finset.range n, (1 - δ) ^ k * (2 * B) :=
        Finset.sum_le_sum (fun k _ => decay T hT s₀ δ hδ1 hD φ hφ g hg B hB k a)
    _ = (∑ k ∈ Finset.range n, (1 - δ) ^ k) * (2 * B) := by rw [Finset.sum_mul]
    _ ≤ (1 / δ) * (2 * B) := by
        gcongr
        have h1 : 0 ≤ 1 - δ := by linarith
        have h2 : 1 - δ < 1 := by linarith
        have := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) h1 h2
        simp only [Finset.range_eq_Ico]
        refine this.trans (le_of_eq ?_)
        rw [pow_zero, sub_sub_cancel]
    _ = 2 * B / δ := by ring

lemma second_moment (T : Matrix S S ℝ) (hT : IsStochastic T) (s₀ : S) (δ : ℝ) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hD : ∀ s, δ ≤ T s s₀) (φ : S → ℝ) (hφ : IsStationaryDist T φ) (g : S → ℝ)
    (hg : ∑ x, φ x * g x = 0) (B : ℝ) (hB : ∀ b, |g b| ≤ B) (n : ℕ) (μ : S → ℝ)
    (hμ : IsProbVec μ) :
    E T μ n (fun s => Ssum g n s ^ 2) ≤ n * (B ^ 2 + 2 * B * (2 * B / δ)) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB s₀)
  induction n generalizing μ with
  | zero => rw [E_zero]; simp [Ssum]
  | succ n ih =>
    rw [E_succ]
    have hrow : ∀ x, IsProbVec (T x) := fun x => ⟨fun y => hT.1 x y, hT.2 x⟩
    have key : ∀ x, E T (T x) n (fun s => Ssum g (n + 1) (Fin.cons x s) ^ 2) ≤
        (n + 1) * (B ^ 2 + 2 * B * (2 * B / δ)) := by
      intro x
      have e : (fun s => Ssum g (n + 1) (Fin.cons x s) ^ 2) =
          fun s => (g x ^ 2 + (2 * g x) * Ssum g n s) + Ssum g n s ^ 2 := by
        funext s; rw [Ssum_cons]; ring
      rw [e, E_add, E_add, E_const T hT (T x) (hT.2 x), E_smul, E_Ssum T hT]
      have h1 : g x ^ 2 ≤ B ^ 2 := by
        have := hB x; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      have h2 : |∑ y, T x y * hsum T g n y| ≤ 2 * B / δ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ y, |T x y * hsum T g n y| ≤ ∑ y, T x y * (2 * B / δ) := by
              refine Finset.sum_le_sum (fun y _ => ?_)
              rw [abs_mul, abs_of_nonneg (hT.1 x y)]
              exact mul_le_mul_of_nonneg_left
                (hsum_bound T hT s₀ δ hδ hδ1 hD φ hφ g hg B hB n y) (hT.1 x y)
          _ = 2 * B / δ := by rw [← Finset.sum_mul, hT.2 x, one_mul]
      have h3 : 2 * g x * ∑ y, T x y * hsum T g n y ≤ 2 * B * (2 * B / δ) := by
        have := abs_mul (2 * g x) (∑ y, T x y * hsum T g n y)
        have h4 : |2 * g x| ≤ 2 * B := by rw [abs_mul]; norm_num; exact hB x
        calc 2 * g x * ∑ y, T x y * hsum T g n y ≤ |2 * g x * ∑ y, T x y * hsum T g n y| :=
              le_abs_self _
          _ = |2 * g x| * |∑ y, T x y * hsum T g n y| := abs_mul _ _
          _ ≤ (2 * B) * (2 * B / δ) := mul_le_mul h4 h2 (abs_nonneg _) (by positivity)
      have h5 := ih (T x) (hrow x)
      push_cast
      nlinarith
    calc ∑ x, μ x * E T (T x) n (fun s => Ssum g (n + 1) (Fin.cons x s) ^ 2)
        ≤ ∑ x, μ x * ((n + 1) * (B ^ 2 + 2 * B * (2 * B / δ))) :=
          Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (key x) (hμ.1 x))
      _ = ((n + 1 : ℕ) : ℝ) * (B ^ 2 + 2 * B * (2 * B / δ)) := by
          rw [← Finset.sum_mul, hμ.2]; push_cast; ring

end LLNp

open LLNp InterferenceDecision

theorem solution {S : Type*} [Fintype S] [DecidableEq S] (T : Matrix S S ℝ) (hT : IsStochastic T)
    (s₀ : S) (δ : ℝ) (hδ : 0 < δ) (hD : ∀ s, δ ≤ T s s₀) (φ : S → ℝ)
    (hφ : IsStationaryDist T φ) (μ : S → ℝ) (hμ : IsProbVec μ) (f : S → ℝ) :
    ConvInProb (Ω := fun N => Fin N → S)
      (fun N s => (if h : 0 < N then μ (s ⟨0, h⟩) else 1) *
        ∏ i : Fin N, if h : (i : ℕ) + 1 < N then T (s i) (s ⟨i + 1, h⟩) else 1)
      (fun N s => (∑ i, f (s i)) / N) (∑ x, φ x * f x) := by
  have hδ1 : δ ≤ 1 := by
    have := hD s₀
    have h2 : T s₀ s₀ ≤ ∑ y, T s₀ y :=
      Finset.single_le_sum (f := fun y => T s₀ y) (fun y _ => hT.1 s₀ y) (Finset.mem_univ s₀)
    rw [hT.2 s₀] at h2; linarith
  set m := ∑ x, φ x * f x with hm
  set g : S → ℝ := fun x => f x - m with hgdef
  have hg : ∑ x, φ x * g x = 0 := by
    simp only [hgdef, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hφ.2.1, one_mul]
    rw [hm]; ring
  set B : ℝ := ∑ x, |g x| with hBdef
  have hB : ∀ b, |g b| ≤ B := fun b =>
    Finset.single_le_sum (f := fun x => |g x|) (fun x _ => abs_nonneg _) (Finset.mem_univ b)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB s₀)
  set K : ℝ := B ^ 2 + 2 * B * (2 * B / δ) with hK
  have hK0 : 0 ≤ K := by positivity
  intro ε hε
  -- Chebyshev
  have hbound : ∀ N : ℕ, 0 < N →
      probOf (fun s : Fin N → S => pw T μ N s) (fun s => ε < |(∑ i, f (s i)) / N - m|) ≤
        K / (N * ε ^ 2) := by
    intro N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hpt : ∀ s : Fin N → S, (if ε < |(∑ i, f (s i)) / N - m| then pw T μ N s else 0) ≤
        pw T μ N s * (Ssum g N s ^ 2 / (N ^ 2 * ε ^ 2)) := by
      intro s
      have hw := pw_nonneg T hT N μ hμ.1 s
      have hrel : (∑ i, f (s i)) / N - m = Ssum g N s / N := by
        simp only [Ssum, hgdef, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp
      split_ifs with h
      · rw [hrel] at h
        have h1 : ε ^ 2 < (Ssum g N s / N) ^ 2 := by
          rw [← sq_abs (Ssum g N s / N)]
          exact pow_lt_pow_left₀ h hε.le (by norm_num)
        have h2 : 1 ≤ Ssum g N s ^ 2 / (N ^ 2 * ε ^ 2) := by
          rw [le_div_iff₀ (by positivity), one_mul]
          rw [div_pow] at h1
          rw [lt_div_iff₀ (by positivity)] at h1
          linarith
        calc pw T μ N s = pw T μ N s * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 hw
      · exact mul_nonneg hw (by positivity)
    unfold probOf
    refine (Finset.sum_le_sum (fun s _ => hpt s)).trans ?_
    have hsm := second_moment T hT s₀ δ hδ hδ1 hD φ hφ g hg B hB N μ hμ
    have : ∑ s, pw T μ N s * (Ssum g N s ^ 2 / (N ^ 2 * ε ^ 2)) =
        E T μ N (fun s => Ssum g N s ^ 2) / (N ^ 2 * ε ^ 2) := by
      unfold E; rw [Finset.sum_div]; congr 1; funext s; ring
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
    calc E T μ N (fun s => Ssum g N s ^ 2) * (N * ε ^ 2) ≤ (N * K) * (N * ε ^ 2) :=
          mul_le_mul_of_nonneg_right hsm (by positivity)
      _ = K * (N ^ 2 * ε ^ 2) := by ring
  have hnn : ∀ N : ℕ, 0 ≤ probOf (fun s : Fin N → S => pw T μ N s)
      (fun s => ε < |(∑ i, f (s i)) / N - m|) := by
    intro N; unfold probOf
    exact Finset.sum_nonneg (fun s _ => by split_ifs; exact pw_nonneg T hT N μ hμ.1 s; rfl)
  have hlim : Tendsto (fun N : ℕ => K / (N * ε ^ 2)) atTop (𝓝 0) := by
    have : Tendsto (fun N : ℕ => (K / ε ^ 2) * (1 / (N : ℝ))) atTop (𝓝 ((K / ε ^ 2) * 0)) :=
      tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat
    rw [mul_zero] at this
    refine this.congr' (Filter.Eventually.of_forall (fun N => ?_))
    simp only
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · field_simp
  refine squeeze_zero' (Filter.Eventually.of_forall hnn) ?_ hlim
  filter_upwards [Filter.eventually_gt_atTop 0] with N hN
  exact hbound N hN
