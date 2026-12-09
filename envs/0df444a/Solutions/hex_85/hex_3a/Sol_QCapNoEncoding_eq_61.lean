-- Prove2me | solution 1 for QCapNoEncoding.eq_61
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-09T19:41:05.45884+00:00
-- url     : https://prove2.me/submissions/619717ce-4916-42ed-b6d8-0ed9376cfd20

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_a0.hex_e5.Def_QCapNoEncoding_Basic
import Definitions.hex_13.hex_2d.Def_QCapNoEncoding_Capacity
import Definitions.hex_66.hex_8c.Def_BNSNoisyChannel_Capacity
import Theorems.hex_77.hex_15.Thm_QCapNoEncoding_eq_5
import Theorems.hex_d9.hex_37.Thm_QCapNoEncoding_eq_6
import Theorems.hex_9d.hex_a7.Thm_QCapNoEncoding_eq_58
import Theorems.hex_06.hex_ab.Thm_QCapNoEncoding_QPSet_subset_QESet

open Matrix Filter Topology
open scoped ComplexOrder

open BNSNoisyChannel QCapNoEncoding

namespace Eq61Proof

/-! ## Section 1: Basic matrix helpers, `erasureChannel`, and `postErase` monotonicity -/

private lemma proj_isHermitian {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    (proj v).IsHermitian := by
  ext i j
  simp [proj, Matrix.conjTranspose_apply, vecMulVec_apply, mul_comm]

private lemma proj_posSemidef {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    (proj v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨proj_isHermitian v, fun x => ?_⟩
  have h : star x ⬝ᵥ (proj v *ᵥ x) = star (star v ⬝ᵥ x) * (star v ⬝ᵥ x) := by
    simp only [proj, mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, Finset.sum_mul,
      star_sum, star_mul', Pi.star_apply, star_star]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  exact star_mul_self_nonneg _

private lemma posSemidef_sum {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (s : Finset κ) (f : κ → Matrix ι ι ℂ) (hf : ∀ k ∈ s, (f k).PosSemidef) :
    (∑ k ∈ s, f k).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private lemma real_smul_posSemidef {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • M).PosSemidef := by
  have h : (c : ℂ) • M = c • M := by ext i j; simp [Complex.real_smul]
  rw [h]
  exact hM.smul hc

private lemma proj_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] (v w : ι → ℂ) :
    proj v *ᵥ w = (star v ⬝ᵥ w) • v := by
  ext i
  simp only [proj, mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma proj_mul_proj {ι : Type} [Fintype ι] [DecidableEq ι] (v w : ι → ℂ) :
    proj v * proj w = (star v ⬝ᵥ w) • vecMulVec v (star w) := by
  ext i j
  simp only [proj, Matrix.mul_apply, dotProduct, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.star_apply]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma trace_proj {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    (proj v).trace = star v ⬝ᵥ v := by
  simp [Matrix.trace, Matrix.diag, proj, vecMulVec_apply, dotProduct, mul_comm]


private lemma isChannel_comp {a b c : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    {F : Op b c} {G : Op a b} (hF : IsChannel F) (hG : IsChannel G) :
    IsChannel (F ∘ G) := by
  obtain ⟨k₁, A, hA_eq, hA_tp⟩ := hF
  obtain ⟨k₂, B, hB_eq, hB_tp⟩ := hG
  refine ⟨k₁ * k₂, fun idx => A (finProdFinEquiv.symm idx).1 * B (finProdFinEquiv.symm idx).2, ?_, ?_⟩
  · intro X
    simp only [Function.comp_apply, hA_eq, hB_eq]
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Matrix.conjTranspose_mul]
    rw [Finset.sum_comm]
    calc ∑ j : Fin k₂, ∑ i : Fin k₁, (B j)ᴴ * (A i)ᴴ * (A i * B j)
        = ∑ j : Fin k₂, (B j)ᴴ * (∑ i : Fin k₁, (A i)ᴴ * A i) * B j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by simp [Matrix.mul_assoc]
      _ = 1 := by simp_rw [hA_tp, Matrix.mul_one]; exact hB_tp

private lemma isChannel_trace {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {F : Op a b} (hF : IsChannel F) (X : Matrix a a ℂ) :
    (F X).trace = X.trace := by
  obtain ⟨k, A, hA_eq, hA_tp⟩ := hF
  rw [hA_eq, Matrix.trace_sum]
  calc ∑ i : Fin k, (A i * X * (A i)ᴴ).trace
      = ∑ i : Fin k, ((A i)ᴴ * A i * X).trace :=
        Finset.sum_congr rfl fun i _ => by rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = ((∑ i : Fin k, (A i)ᴴ * A i) * X).trace := by rw [Matrix.sum_mul, Matrix.trace_sum]
    _ = X.trace := by rw [hA_tp, Matrix.one_mul]

private lemma tensorPow_apply {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (n : ℕ) (N : Op a b) (X : Matrix (Fin n → a) (Fin n → a) ℂ)
    (u v : Fin n → b) :
    tensorPow n N X u v =
      ∑ x : Fin n → a, ∑ y : Fin n → a,
        X x y * ∏ i : Fin n, N (Matrix.single (x i) (y i) 1) (u i) (v i) := by
  let M : (Fin n → a) → (Fin n → a) → Matrix (Fin n → b) (Fin n → b) ℂ :=
    fun x y u' v' => ∏ i : Fin n, N (Matrix.single (x i) (y i) 1) (u' i) (v' i)
  have h : tensorPow n N X = ∑ x : Fin n → a, ∑ y : Fin n → a, X x y • M x y := rfl
  rw [h, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]

private lemma isChannel_tensorPow {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (n : ℕ) {χ : Op a b} (hχ : IsChannel χ) :
    IsChannel (tensorPow n χ) := by
  obtain ⟨mχ, Kχ, hKχ_eq, hKχ_tp⟩ := hχ
  let eF := (Fintype.equivFin (Fin n → Fin mχ)).symm
  let A : (Fin n → Fin mχ) → Matrix (Fin n → b) (Fin n → a) ℂ :=
    fun f u v => ∏ t : Fin n, Kχ (f t) (u t) (v t)
  refine ⟨_, fun idx => A (eF idx), ?_, ?_⟩
  · intro X; dsimp only
    rw [Equiv.sum_comp eF (fun f => A f * X * (A f)ᴴ)]
    ext u v; rw [tensorPow_apply]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hKs : ∀ (x y : Fin n → a) (t : Fin n),
        χ (Matrix.single (x t) (y t) 1) (u t) (v t) =
        ∑ j : Fin mχ, Kχ j (u t) (x t) * star (Kχ j (v t) (y t)) := by
      intro x y t; rw [hKχ_eq]
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (y t)]
      · rw [Finset.sum_eq_single (x t)]
        · simp
        · intro r _ hr; simp [Ne.symm hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c _ hc
        have h0 : ∑ r : a, Kχ j (u t) r * (if x t = r ∧ y t = c then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun r _ => by simp [Ne.symm hc]
        rw [h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hKs]
    have hprod : ∀ x y : Fin n → a,
        ∏ t : Fin n, ∑ j : Fin mχ, Kχ j (u t) (x t) * star (Kχ j (v t) (y t)) =
        ∑ f : Fin n → Fin mχ, A f u x * star (A f v y) := by
      intro x y; rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun f _ => by simp only [A, Finset.prod_mul_distrib, star_prod]
    simp_rw [hprod, Finset.mul_sum]
    calc ∑ x, ∑ y, ∑ f, X x y * (A f u x * star (A f v y))
        = ∑ x, ∑ f, ∑ y, X x y * (A f u x * star (A f v y)) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ f, ∑ x, ∑ y, X x y * (A f u x * star (A f v y)) :=
          Finset.sum_comm
      _ = ∑ f, ∑ y, (∑ x, A f u x * X x y) * star (A f v y) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
  · dsimp only
    rw [Equiv.sum_comp eF (fun f => (A f)ᴴ * A f)]
    ext x y
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [A]
    have h1 : ∀ f : Fin n → Fin mχ, ∑ u : Fin n → b,
        star (∏ t, Kχ (f t) (u t) (x t)) * (∏ t, Kχ (f t) (u t) (y t)) =
        ∏ t, ∑ u_t : b, star (Kχ (f t) u_t (x t)) * Kχ (f t) u_t (y t) := by
      intro f; rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun u _ => by rw [star_prod, ← Finset.prod_mul_distrib]
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun t j => ∑ u_t : b, star (Kχ j u_t (x t)) * Kχ j u_t (y t))]
    have htp_e : ∀ t : Fin n, ∑ j : Fin mχ, ∑ u_t : b,
        star (Kχ j u_t (x t)) * Kχ j u_t (y t) = if x t = y t then 1 else 0 := by
      intro t
      have := congr_fun (congr_fun hKχ_tp (x t)) (y t)
      simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
    simp_rw [htp_e, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [if_neg hxy]
      have hex : ∃ t : Fin n, x t ≠ y t := by by_contra h; push Not at h; exact hxy (funext h)
      obtain ⟨t, ht⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])

private lemma tensorPow_comp {a b c : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    (n : ℕ) {F : Op b c} {G : Op a b} (hF : IsChannel F) :
    tensorPow n (F ∘ G) = tensorPow n F ∘ tensorPow n G := by
  obtain ⟨kF, AF, hAF_eq, _⟩ := hF
  have hF_lin : ∀ M : Matrix b b ℂ,
      F M = ∑ p : b, ∑ q : b, M p q • F (Matrix.single p q 1) := by
    intro M
    have hM : M = ∑ p : b, ∑ q : b, M p q • Matrix.single p q (1 : ℂ) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro q _ hq; simp [hq]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro p _ hp; exact Finset.sum_eq_zero fun q _ => by simp [hp]
      · intro h; exact absurd (Finset.mem_univ i) h
    conv_lhs => rw [hM]
    simp only [hAF_eq, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => by rw [Finset.smul_sum]
  funext X
  ext u v
  simp only [Function.comp_apply, tensorPow_apply]
  let PG : (Fin n → a) → (Fin n → a) → (Fin n → b) → (Fin n → b) → ℂ :=
    fun x y p q => ∏ i : Fin n, G (Matrix.single (x i) (y i) 1) (p i) (q i)
  let PF : (Fin n → b) → (Fin n → b) → ℂ :=
    fun p q => ∏ i : Fin n, F (Matrix.single (p i) (q i) 1) (u i) (v i)
  have hinner : ∀ x y : Fin n → a,
      ∏ i : Fin n, F (G (Matrix.single (x i) (y i) 1)) (u i) (v i) =
      ∑ p : Fin n → b, ∑ q : Fin n → b, PG x y p q * PF p q := by
    intro x y
    have hstep : ∀ i : Fin n, F (G (Matrix.single (x i) (y i) 1)) (u i) (v i) =
        ∑ pq : b × b, G (Matrix.single (x i) (y i) 1) pq.1 pq.2 *
          F (Matrix.single pq.1 pq.2 1) (u i) (v i) := by
      intro i
      rw [hF_lin (G (Matrix.single (x i) (y i) 1)), Fintype.sum_prod_type]
      simp [Matrix.sum_apply, Matrix.smul_apply]
    simp_rw [hstep, Fintype.prod_sum]
    let e : (Fin n → b × b) ≃ (Fin n → b) × (Fin n → b) :=
      { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        invFun := fun pq i => (pq.1 i, pq.2 i)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [PG, PF, e, Equiv.coe_fn_symm_mk, Finset.prod_mul_distrib]
  simp_rw [hinner, Finset.mul_sum]
  change ∑ x, ∑ y, ∑ p, ∑ q, X x y * (PG x y p q * PF p q) =
      ∑ p, ∑ q, (∑ x, ∑ y, X x y * PG x y p q) * PF p q
  calc ∑ x, ∑ y, ∑ p, ∑ q, X x y * (PG x y p q * PF p q)
      = ∑ p, ∑ q, ∑ x, ∑ y, X x y * PG x y p q * PF p q := by
        trans ∑ x, ∑ p, ∑ y, ∑ q, X x y * (PG x y p q * PF p q)
        · exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        trans ∑ x, ∑ q, ∑ y, X x y * (PG x y p q * PF p q)
        · exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun x _ =>
          Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ p, ∑ q, (∑ x, ∑ y, X x y * PG x y p q) * PF p q := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm

private lemma erasureChannel_isChannel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsChannel (erasureChannel p) := by
  let A : Fin 3 → Matrix (Fin 3) (Fin 2) ℂ := fun k =>
    match k with
    | ⟨0, _⟩ => ((Real.sqrt (1 - p) : ℝ) : ℂ) • erasureEmbed
    | ⟨1, _⟩ => ((Real.sqrt p : ℝ) : ℂ) • Matrix.single (2 : Fin 3) (0 : Fin 2) 1
    | ⟨2, _⟩ => ((Real.sqrt p : ℝ) : ℂ) • Matrix.single (2 : Fin 3) (1 : Fin 2) 1
  have h1p : ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) = ((1 - p : ℝ) : ℂ) := by
    norm_cast; exact Real.mul_self_sqrt (by linarith)
  have hp : ((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) = (p : ℂ) := by
    norm_cast; exact Real.mul_self_sqrt hp0
  refine ⟨3, A, fun X => ?_, ?_⟩
  · ext u v
    simp only [erasureChannel, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, erasureEmbed, Matrix.single, Matrix.of_apply,
      Matrix.trace, Matrix.diag, Fin.sum_univ_two, A, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    fin_cases u <;> fin_cases v <;> simp <;>
      first | (rw [mul_right_comm _ (X _ _), h1p]; push_cast; ring)
            | (have h : ∀ z : ℂ, (Real.sqrt p : ℂ) * z * (Real.sqrt p : ℂ) = (p : ℂ) * z := by
                intro z; rw [mul_right_comm, hp]
               simp_rw [h]; ring)
  · ext a b
    simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, erasureEmbed, Matrix.single, Matrix.of_apply, Matrix.one_apply, A,
      smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
    fin_cases a <;> fin_cases b <;> simp
    · rw [h1p, hp]; push_cast; ring
    · rw [h1p, hp]; push_cast; ring

private noncomputable def postErase (r : ℝ) : Op (Fin 3) (Fin 3) :=
  let K : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ := fun k =>
    match k with
    | ⟨0, _⟩ => ((Real.sqrt (1 - r) : ℝ) : ℂ) • (Matrix.single 0 0 1 + Matrix.single 1 1 1)
    | ⟨1, _⟩ => ((Real.sqrt r : ℝ) : ℂ) • Matrix.single 2 0 1
    | ⟨2, _⟩ => ((Real.sqrt r : ℝ) : ℂ) • Matrix.single 2 1 1
    | ⟨3, _⟩ => Matrix.single 2 2 1
  fun X => ∑ k : Fin 4, K k * X * (K k)ᴴ

private lemma postErase_isChannel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsChannel (postErase r) := by
  let K : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ := fun k =>
    match k with
    | ⟨0, _⟩ => ((Real.sqrt (1 - r) : ℝ) : ℂ) • (Matrix.single 0 0 1 + Matrix.single 1 1 1)
    | ⟨1, _⟩ => ((Real.sqrt r : ℝ) : ℂ) • Matrix.single 2 0 1
    | ⟨2, _⟩ => ((Real.sqrt r : ℝ) : ℂ) • Matrix.single 2 1 1
    | ⟨3, _⟩ => Matrix.single 2 2 1
  have h1r : ((Real.sqrt (1 - r) : ℝ) : ℂ) * ((Real.sqrt (1 - r) : ℝ) : ℂ) = ((1 - r : ℝ) : ℂ) := by
    norm_cast; exact Real.mul_self_sqrt (by linarith)
  have hr : ((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ) = (r : ℂ) := by
    norm_cast; exact Real.mul_self_sqrt hr0
  refine ⟨4, K, fun _ => rfl, ?_⟩
  ext u v
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, Matrix.add_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply,
    Matrix.one_apply, K, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
  fin_cases u <;> fin_cases v <;> simp
  · rw [h1r, hr]; push_cast; ring
  · rw [h1r, hr]; push_cast; ring

private lemma postErase_comp_erasureChannel {p' r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    postErase r ∘ erasureChannel p' = erasureChannel ((1 - p') * r + p') := by
  have h1r : ((Real.sqrt (1 - r) : ℝ) : ℂ) * ((Real.sqrt (1 - r) : ℝ) : ℂ) = ((1 - r : ℝ) : ℂ) := by
    norm_cast; exact Real.mul_self_sqrt (by linarith)
  have hr : ((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ) = (r : ℂ) := by
    norm_cast; exact Real.mul_self_sqrt hr0
  funext X; ext u v
  simp only [Function.comp_apply, postErase, erasureChannel, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, erasureEmbed, Matrix.single, Matrix.of_apply, Matrix.trace, Matrix.diag,
    smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
  fin_cases u <;> fin_cases v <;> simp
  · rw [mul_right_comm _ _ ((Real.sqrt (1 - r) : ℝ) : ℂ), h1r]; push_cast; ring
  · rw [mul_right_comm _ _ ((Real.sqrt (1 - r) : ℝ) : ℂ), h1r]; push_cast; ring
  · rw [mul_right_comm _ _ ((Real.sqrt (1 - r) : ℝ) : ℂ), h1r]; push_cast; ring
  · rw [mul_right_comm _ _ ((Real.sqrt (1 - r) : ℝ) : ℂ), h1r]; push_cast; ring
  · have h : ∀ z : ℂ, ((Real.sqrt r : ℝ) : ℂ) * z * ((Real.sqrt r : ℝ) : ℂ) = (r : ℂ) * z :=
      fun z => by rw [mul_right_comm, hr]
    simp_rw [h]; push_cast; ring

private lemma QE_erasureChannel_upper {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    QE (erasureChannel p) ≤ max (1 - 2 * p) 0 := by
  have hlt_half : ∀ q : ℝ, 0 ≤ q → q < 1 / 2 → QE (erasureChannel q) ≤ 1 - 2 * q := by
    intro q hq0 hq
    obtain ⟨L₁, hL₁, _, _, hQE⟩ := QCapNoEncoding.eq_6 (erasureChannel q)
      (erasureChannel_isChannel hq0 (by linarith))
    obtain ⟨⟨L₂, hL₂, hL₂_le⟩, _⟩ := QCapNoEncoding.eq_58 q hq0 hq
    have hEq : L₁ = L₂ := tendsto_nhds_unique hL₁ hL₂
    linarith
  by_cases hp : p < 1 / 2
  · exact le_trans (hlt_half p hp0 hp) (le_max_left _ _)
  · push Not at hp
    suffices h0 : QE (erasureChannel p) ≤ 0 by exact le_trans h0 (le_max_right _ _)
    by_contra hpos; push Not at hpos
    let ε : ℝ := QE (erasureChannel p)
    let p' : ℝ := (1 - min (ε / 2) (1 / 2)) / 2
    have hp'0 : 0 ≤ p' := by
      have : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      dsimp only [p']; linarith
    have hp'lt : p' < 1 / 2 := by
      have : 0 < min (ε / 2) (1 / 2) := lt_min (by dsimp only [ε]; linarith) (by norm_num)
      dsimp only [p']; linarith
    have h1mp' : 1 - 2 * p' ≤ ε / 2 := by
      have : min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
      dsimp only [p']; linarith
    let r : ℝ := (p - p') / (1 - p')
    have hr0 : 0 ≤ r := div_nonneg (by linarith) (by linarith)
    have hr1 : r ≤ 1 := by dsimp only [r]; rw [div_le_one (by linarith)]; linarith
    have hcomp : postErase r ∘ erasureChannel p' = erasureChannel p := by
      rw [postErase_comp_erasureChannel hr0 hr1]
      congr 1; dsimp only [r]; field_simp [show 1 - p' ≠ 0 by linarith]; ring
    have hsub : QESet (erasureChannel p) ⊆ QESet (erasureChannel p') := by
      intro q hq δ hδ
      obtain ⟨N, hN, ρ, E, D, hρ, hE, hD, hq_eq, hfid⟩ := hq δ hδ
      refine ⟨N, hN, ρ, E, D ∘ tensorPow N (postErase r), hρ, hE,
        isChannel_comp hD (isChannel_tensorPow N (postErase_isChannel hr0 hr1)), hq_eq, ?_⟩
      have htp : tensorPow N (erasureChannel p) =
          tensorPow N (postErase r) ∘ tensorPow N (erasureChannel p') := by
        rw [← hcomp, tensorPow_comp N (postErase_isChannel hr0 hr1)]
      simpa [Function.comp_assoc, htp] using hfid
    have hne := (QCapNoEncoding.eq_5 (erasureChannel p) (erasureChannel_isChannel hp0 hp1)).1
    have hbdd := (QCapNoEncoding.eq_5 (erasureChannel p') (erasureChannel_isChannel hp'0 (by linarith))).2.1
    have hle : QE (erasureChannel p) ≤ QE (erasureChannel p') := csSup_le_csSup hbdd hne hsub
    have hle' := hlt_half p' hp'0 hp'lt
    dsimp only [ε] at h1mp'
    linarith


private lemma QPSet_nonempty_and_bddAbove {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Nonempty a] {χ : Op a b} (hχ : IsChannel χ) :
    (QPSet χ).Nonempty ∧ BddAbove (QPSet χ) ∧ 0 ∈ QPSet χ := by
  obtain ⟨a₀⟩ := ‹Nonempty a›
  have h0 : (0 : ℝ) ∈ QPSet χ := by
    intro ε hε
    let e₀ : (Fin 1 → a) → ℂ := fun f => if f = fun _ => a₀ then 1 else 0
    have he₀ : star e₀ ⬝ᵥ e₀ = 1 := by simp [dotProduct, e₀]
    let V : Submodule ℂ ((Fin 1 → a) → ℂ) := Submodule.span ℂ {e₀}
    have hV_dim : Module.finrank ℂ V = 1 := by
      refine finrank_span_singleton ?_
      intro h0
      have := congr_fun h0 (fun _ => a₀)
      simp [e₀] at this
    let D : Op (Fin 1 → b) (Fin 1 → a) := fun X => X.trace • proj e₀
    have hD : IsChannel D := by
      let eb := (Fintype.equivFin (Fin 1 → b)).symm
      let Kz : (Fin 1 → b) → Matrix (Fin 1 → a) (Fin 1 → b) ℂ :=
        fun z i j => e₀ i * if j = z then 1 else 0
      refine ⟨_, fun k => Kz (eb k), fun X => ?_, ?_⟩
      · rw [Equiv.sum_comp eb (fun z => Kz z * X * (Kz z)ᴴ)]
        ext x y
        simp only [D, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.smul_apply, proj, vecMulVec_apply, Pi.star_apply, smul_eq_mul,
          Matrix.trace, Matrix.diag]
        simp only [Kz]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_eq_single z]
        · rw [Finset.sum_eq_single z]
          · simp [mul_comm, mul_left_comm, mul_assoc]
          · intro w _ hw; simp [hw]
          · intro h; exact absurd (Finset.mem_univ z) h
        · intro w _ hw; simp [hw]
        · intro h; exact absurd (Finset.mem_univ z) h
      · rw [Equiv.sum_comp eb (fun z => (Kz z)ᴴ * Kz z)]
        ext u v
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
        simp only [Kz]
        rw [Finset.sum_eq_single u]
        · by_cases huv : u = v
          · subst huv
            simp only [↓reduceIte, mul_one]
            simpa [dotProduct, Pi.star_apply] using he₀
          · simp [huv, Ne.symm huv]
        · intro z _ hz; exact Finset.sum_eq_zero fun x _ => by simp [Ne.symm hz]
        · intro h; exact absurd (Finset.mem_univ u) h
    refine ⟨1, le_rfl, V, D, by omega, hD, by simp [hV_dim], fun ψ hψ hψ_unit => ?_⟩
    rcases Submodule.mem_span_singleton.mp hψ with ⟨c, rfl⟩
    have hnorm : Complex.normSq c = 1 := by
      unfold IsUnitVec at hψ_unit
      simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, he₀, mul_one] at hψ_unit
      have hre := congr_arg Complex.re hψ_unit
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at hre
      exact hre
    have hproj : proj (c • e₀) = proj e₀ := by
      ext i j
      simp only [proj, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, star_smul, Pi.star_apply]
      calc c * e₀ i * (star c * star (e₀ j)) = (c * star c) * (e₀ i * star (e₀ j)) := by ring
        _ = e₀ i * star (e₀ j) := by rw [Complex.star_def, Complex.mul_conj, hnorm]; simp
    have htr : (tensorPow 1 χ (proj e₀)).trace = 1 := by
      rw [isChannel_trace (isChannel_tensorPow 1 hχ), trace_proj, he₀]
    simp only [Function.comp_apply, hproj, D, htr, one_smul]
    unfold expect
    rw [proj_mulVec]
    have hval : star (c • e₀) ⬝ᵥ ((star e₀ ⬝ᵥ (c • e₀)) • e₀) = 1 := by
      simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, he₀, mul_one]
      rw [Complex.star_def, Complex.mul_conj, hnorm]; simp
    rw [hval, Complex.one_re]
    linarith
  have hbdd : BddAbove (QPSet χ) := by
    refine ⟨Real.logb 2 (Fintype.card a), fun q hq => ?_⟩
    obtain ⟨N, hN, V, _, hV_pos, _, hq_eq, _⟩ := hq 1 one_pos
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hdim_le : Module.finrank ℂ V ≤ (Fintype.card a) ^ N := by
      have h1 := Submodule.finrank_le V
      simpa [Module.finrank_pi, Fintype.card_fun, Fintype.card_fin] using h1
    have hlog : Real.logb 2 (Module.finrank ℂ V) ≤ (N : ℝ) * Real.logb 2 (Fintype.card a) := by
      calc Real.logb 2 (Module.finrank ℂ V)
          ≤ Real.logb 2 (((Fintype.card a) ^ N : ℕ) : ℝ) :=
            Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr hV_pos) (Nat.cast_le.mpr hdim_le)
        _ = (N : ℝ) * Real.logb 2 (Fintype.card a) := by rw [Nat.cast_pow, Real.logb_pow]
    rw [← hq_eq, div_le_iff₀ hNpos, mul_comm]
    exact hlog
  exact ⟨⟨0, h0⟩, hbdd, h0⟩

/-! ## Section 3: Random CSS code lower bound `QP (erasureChannel p) ≥ max (1 - 2 * p) 0` -/

private lemma erasureChannel_single (p : ℝ) (a b : Fin 2) (u v : Fin 3) :
    erasureChannel p (Matrix.single a b 1) u v =
      if u = 2 ∧ v = 2 then (if a = b then (p : ℂ) else 0)
      else if (u : ℕ) = (a : ℕ) ∧ (v : ℕ) = (b : ℕ) then ((1 - p : ℝ) : ℂ)
      else 0 := by
  simp only [erasureChannel, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, erasureEmbed, Matrix.conjTranspose_apply, Matrix.single,
    Matrix.trace, Matrix.diag, Matrix.of_apply]
  fin_cases a <;> fin_cases b <;> fin_cases u <;> fin_cases v <;> simp

private lemma QP_erasureChannel_zero_ge : 1 ≤ QP (erasureChannel 0) := by
  have h1 : (1 : ℝ) ∈ QPSet (erasureChannel 0) := by
    intro ε hε
    let K0 : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 3) ℂ :=
      fun x u => if (x 0 : ℕ) = (u 0 : ℕ) then 1 else 0
    let K1 : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 3) ℂ :=
      fun x u => if x 0 = 0 ∧ u 0 = 2 then 1 else 0
    let D : Op (Fin 1 → Fin 3) (Fin 1 → Fin 2) :=
      fun X => K0 * X * K0ᴴ + K1 * X * K1ᴴ
    have hD : IsChannel D := by
      let K : Fin 2 → Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 3) ℂ := fun k =>
        match k with
        | ⟨0, _⟩ => K0
        | ⟨1, _⟩ => K1
      refine ⟨2, K, fun X => by simp [D, Fin.sum_univ_two, K], ?_⟩
      ext u v
      simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply]
      simp only [K, K0, K1]
      have hu : u = fun _ => u 0 := funext fun i => by rw [Fin.eq_zero i]
      have hv : v = fun _ => v 0 := funext fun i => by rw [Fin.eq_zero i]
      have hcard : ∀ f : (Fin 1 → Fin 2) → ℂ, ∑ x : Fin 1 → Fin 2, f x =
          f (fun _ => 0) + f (fun _ => 1) := by
        intro f
        let e : (Fin 1 → Fin 2) ≃ Fin 2 := Equiv.funUnique (Fin 1) (Fin 2)
        rw [← e.symm.sum_comp, Fin.sum_univ_two]
        rfl
      rw [hcard, hcard]
      have huv : (u = v) ↔ u 0 = v 0 := ⟨fun h => congr_fun h 0, fun h => by rw [hu, hv, h]⟩
      simp only [huv]
      generalize u 0 = a; generalize v 0 = b
      fin_cases a <;> fin_cases b <;> simp
    refine ⟨1, le_rfl, (⊤ : Submodule ℂ ((Fin 1 → Fin 2) → ℂ)), D, ?_, hD, ?_, ?_⟩
    · simp [Module.finrank_pi, Fintype.card_fun]
    · simp [Module.finrank_pi, Fintype.card_fun, Real.logb_self_eq_one one_lt_two]
    · intro ψ _ hψ
      have hchan : (D ∘ tensorPow 1 (erasureChannel 0)) (proj ψ) = proj ψ := by
        ext x y
        simp only [Function.comp_apply, D, Matrix.add_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, tensorPow_apply, Fin.prod_univ_one, erasureChannel_single,
          Complex.ofReal_zero, sub_zero, Complex.ofReal_one]
        simp only [K0, K1]
        have hsum3 : ∀ f : (Fin 1 → Fin 3) → ℂ, ∑ u : Fin 1 → Fin 3, f u =
            f (fun _ => 0) + f (fun _ => 1) + f (fun _ => 2) := by
          intro f
          let e : (Fin 1 → Fin 3) ≃ Fin 3 := Equiv.funUnique (Fin 1) (Fin 3)
          rw [← e.symm.sum_comp, Fin.sum_univ_three]; rfl
        have hsum2 : ∀ f : (Fin 1 → Fin 2) → ℂ, ∑ a : Fin 1 → Fin 2, f a =
            f (fun _ => 0) + f (fun _ => 1) := by
          intro f
          let e : (Fin 1 → Fin 2) ≃ Fin 2 := Equiv.funUnique (Fin 1) (Fin 2)
          rw [← e.symm.sum_comp, Fin.sum_univ_two]; rfl
        simp only [hsum3, hsum2]
        have hx : x = fun _ => x 0 := funext fun i => by rw [Fin.eq_zero i]
        have hy : y = fun _ => y 0 := funext fun i => by rw [Fin.eq_zero i]
        conv_rhs => rw [hx, hy]
        generalize x 0 = a; generalize y 0 = b
        fin_cases a <;> fin_cases b <;> simp
      rw [hchan]
      unfold expect
      rw [proj_mulVec, hψ, one_smul, hψ, Complex.one_re]
      linarith
  have hbdd := (QPSet_nonempty_and_bddAbove (erasureChannel_isChannel le_rfl zero_le_one)).2.1
  exact le_csSup hbdd h1

/-! ### Elementary binomial moments and Chebyshev tail bound -/

private lemma finset_binomial_moments (n : ℕ) (p : ℝ) :
    (∑ E : Finset (Fin n), p ^ E.card * (1 - p) ^ (n - E.card) = 1) ∧
    (∑ E : Finset (Fin n), (E.card : ℝ) * (p ^ E.card * (1 - p) ^ (n - E.card)) = (n : ℝ) * p) ∧
    (∑ E : Finset (Fin n), ((E.card : ℝ) - (n : ℝ) * p) ^ 2 *
      (p ^ E.card * (1 - p) ^ (n - E.card)) = (n : ℝ) * p * (1 - p)) := by
  induction n with
  | zero =>
    have hdef : (default : Finset (Fin 0)) = ∅ := Subsingleton.elim _ _
    simp [Finset.univ_unique, hdef]
  | succ m ih =>
    rcases ih with ⟨h0, h1, h2⟩
    let e : Finset (Fin (m + 1)) ≃ Bool × Finset (Fin m) :=
      { toFun := fun E => (0 ∈ E, (E.erase 0).preimage Fin.succ (Fin.succ_injective m).injOn)
        invFun := fun q => if q.1 then insert 0 (q.2.map ⟨Fin.succ, Fin.succ_injective _⟩)
          else q.2.map ⟨Fin.succ, Fin.succ_injective _⟩
        left_inv := fun E => by
          ext i
          refine Fin.cases ?_ (fun j => ?_) i
          · by_cases h0E : (0 : Fin (m + 1)) ∈ E <;> simp [h0E]
          · by_cases h0E : (0 : Fin (m + 1)) ∈ E <;> simp [h0E, Fin.succ_ne_zero]
        right_inv := fun ⟨b, S⟩ => by
          cases b <;> ext
          · simp
          · simp [Fin.succ_ne_zero]
          · simp
          · simp [Fin.succ_ne_zero] }
    have hcard_f : ∀ S : Finset (Fin m), (e.symm (false, S)).card = S.card := fun S => by
      simp [e]
    have hcard_t : ∀ S : Finset (Fin m), (e.symm (true, S)).card = S.card + 1 := fun S => by
      simp only [e, Equiv.coe_fn_symm_mk, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp [Fin.succ_ne_zero]), Finset.card_map]
    have hsplit : ∀ f : Finset (Fin (m + 1)) → ℝ,
        ∑ E : Finset (Fin (m + 1)), f E =
        (∑ S : Finset (Fin m), f (e.symm (false, S))) +
        (∑ S : Finset (Fin m), f (e.symm (true, S))) := by
      intro f
      rw [← e.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    have hsub_f : ∀ S : Finset (Fin m), m + 1 - S.card = (m - S.card) + 1 := fun S => by
      have := S.card_le_univ; rw [Fintype.card_fin] at this; omega
    have hsub_t : ∀ S : Finset (Fin m), m + 1 - (S.card + 1) = m - S.card := fun S => by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hsplit]
      simp_rw [hcard_f, hcard_t, hsub_f, hsub_t, pow_succ]
      have ha : ∑ S : Finset (Fin m), p ^ S.card * ((1 - p) ^ (m - S.card) * (1 - p)) =
          (1 - p) * ∑ S : Finset (Fin m), p ^ S.card * (1 - p) ^ (m - S.card) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => by ring
      have hb : ∑ S : Finset (Fin m), p ^ S.card * p * (1 - p) ^ (m - S.card) =
          p * ∑ S : Finset (Fin m), p ^ S.card * (1 - p) ^ (m - S.card) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => by ring
      rw [ha, hb, h0]; ring
    · rw [hsplit]
      simp_rw [hcard_f, hcard_t, hsub_f, hsub_t, pow_succ, Nat.cast_add, Nat.cast_one]
      have ha : ∑ S : Finset (Fin m), (S.card : ℝ) * (p ^ S.card * ((1 - p) ^ (m - S.card) * (1 - p))) =
          (1 - p) * ∑ S : Finset (Fin m), (S.card : ℝ) * (p ^ S.card * (1 - p) ^ (m - S.card)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => by ring
      have hb : ∑ S : Finset (Fin m), ((S.card : ℝ) + 1) * (p ^ S.card * p * (1 - p) ^ (m - S.card)) =
          p * (∑ S : Finset (Fin m), (S.card : ℝ) * (p ^ S.card * (1 - p) ^ (m - S.card))) +
          p * (∑ S : Finset (Fin m), p ^ S.card * (1 - p) ^ (m - S.card)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun S _ => by ring
      rw [ha, hb, h0, h1]; push_cast; ring
    · rw [hsplit]
      simp_rw [hcard_f, hcard_t, hsub_f, hsub_t, Nat.cast_add, Nat.cast_one]
      have hlin : ∑ S : Finset (Fin m), ((S.card : ℝ) - (m : ℝ) * p) *
          (p ^ S.card * (1 - p) ^ (m - S.card)) = 0 := by
        have : ∑ S : Finset (Fin m), ((S.card : ℝ) - (m : ℝ) * p) *
            (p ^ S.card * (1 - p) ^ (m - S.card)) =
            (∑ S : Finset (Fin m), (S.card : ℝ) * (p ^ S.card * (1 - p) ^ (m - S.card))) -
            (m : ℝ) * p * (∑ S : Finset (Fin m), p ^ S.card * (1 - p) ^ (m - S.card)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun S _ => by ring
        rw [this, h0, h1]; ring
      have ha : ∑ S : Finset (Fin m), ((S.card : ℝ) - ((m : ℝ) + 1) * p) ^ 2 *
            (p ^ S.card * (1 - p) ^ (m - S.card + 1)) =
          (1 - p) * (∑ S : Finset (Fin m), ((S.card : ℝ) - (m : ℝ) * p) ^ 2 *
            (p ^ S.card * (1 - p) ^ (m - S.card))) -
          2 * p * (1 - p) * (∑ S : Finset (Fin m), ((S.card : ℝ) - (m : ℝ) * p) *
            (p ^ S.card * (1 - p) ^ (m - S.card))) +
          p ^ 2 * (1 - p) * (∑ S : Finset (Fin m), p ^ S.card * (1 - p) ^ (m - S.card)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun S _ => by rw [pow_succ (1 - p) (m - S.card)]; ring
      have hb : ∑ S : Finset (Fin m), (((S.card : ℝ) + 1) - ((m : ℝ) + 1) * p) ^ 2 *
            (p ^ (S.card + 1) * (1 - p) ^ (m - S.card)) =
          p * (∑ S : Finset (Fin m), ((S.card : ℝ) - (m : ℝ) * p) ^ 2 *
            (p ^ S.card * (1 - p) ^ (m - S.card))) +
          2 * p * (1 - p) * (∑ S : Finset (Fin m), ((S.card : ℝ) - (m : ℝ) * p) *
            (p ^ S.card * (1 - p) ^ (m - S.card))) +
          p * (1 - p) ^ 2 * (∑ S : Finset (Fin m), p ^ S.card * (1 - p) ^ (m - S.card)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun S _ => by rw [pow_succ p S.card]; ring
      rw [ha, hb, h0, h2, hlin]; ring

/-! ### GL_n(ZMod 2) transitivity and random CSS code existence -/

private lemma gl_zmod2_transitive {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ZMod 2) (hx : x ≠ 0) :
    ∃ P : Matrix.GeneralLinearGroup (Fin n) (ZMod 2),
      P.val *ᵥ (Pi.single (⟨0, by omega⟩ : Fin n) (1 : ZMod 2)) = x := by
  have hex : ∃ i₀ : Fin n, x i₀ = 1 := by
    rcases Function.ne_iff.mp hx with ⟨i₀, hi₀⟩
    refine ⟨i₀, ?_⟩
    have hx01 : x i₀ = 0 ∨ x i₀ = 1 := by
      generalize x i₀ = v
      fin_cases v
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hx01 with h | h
    · exact absurd h hi₀
    · exact h
  rcases hex with ⟨i₀, hi₀⟩
  let z0 : Fin n := ⟨0, by omega⟩
  let S : Matrix (Fin n) (Fin n) (ZMod 2) :=
    fun i j => if j = Equiv.swap z0 i₀ i then 1 else 0
  have hSS : S * S = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply]
    simp only [S]
    rw [Finset.sum_eq_single (Equiv.swap z0 i₀ i)]
    · simp only [↓reduceIte, one_mul, Equiv.swap_apply_self]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  let x' : Fin n → ZMod 2 := S *ᵥ x
  have hx'0 : x' z0 = 1 := by
    simp only [x', mulVec, dotProduct]
    simp only [S]
    rw [Finset.sum_eq_single i₀]
    · simp [hi₀]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  let L : Matrix (Fin n) (Fin n) (ZMod 2) :=
    fun i j => if j = z0 then x' i else if i = j then 1 else 0
  have hLL : L * L = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply]
    simp only [L]
    by_cases hj : j = z0
    · subst hj
      by_cases hi : i = z0
      · subst hi
        rw [Finset.sum_eq_single z0]
        · simp [hx'0]
        · intro k _ hk; simp [hk, Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ z0) h
      · have hpair : ∑ k : Fin n, (if k = z0 then x' i else if i = k then 1 else 0) * x' k =
            x' i * x' z0 + 1 * x' i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
          simp only [↓reduceIte]
          congr 1
          rw [Finset.sum_eq_single i]
          · simp [hi]
          · intro k hk hki
            have hkz : k ≠ z0 := (Finset.mem_erase.mp hk).1
            simp [hkz, Ne.symm hki]
          · intro h; exact absurd (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) h
        simp only [↓reduceIte] at hpair ⊢
        rw [if_neg hi, hpair, hx'0, mul_one, one_mul]
        generalize x' i = v; fin_cases v <;> decide
    · rw [Finset.sum_eq_single j]
      · by_cases hij : i = j <;> simp [hj, hij]
      · intro k _ hkj; simp [hj, hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
  let P : Matrix.GeneralLinearGroup (Fin n) (ZMod 2) :=
    { val := S * L
      inv := L * S
      val_inv := by calc S * L * (L * S) = S * (L * L) * S := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hLL, Matrix.mul_one, hSS]
      inv_val := by calc L * S * (S * L) = L * (S * S) * L := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hSS, Matrix.mul_one, hLL] }
  refine ⟨P, ?_⟩
  have hLe : L *ᵥ Pi.single z0 (1 : ZMod 2) = x' := by
    ext i; simp [mulVec, dotProduct, L, Pi.single_apply]
  calc (S * L) *ᵥ Pi.single z0 1 = S *ᵥ (L *ᵥ Pi.single z0 1) := by rw [Matrix.mulVec_mulVec]
    _ = S *ᵥ (S *ᵥ x) := by rw [hLe]
    _ = (S * S) *ᵥ x := by rw [Matrix.mulVec_mulVec]
    _ = x := by rw [hSS, Matrix.one_mulVec]

private lemma gl_zmod2_subspace_hit_count {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ n)
    (S : Finset (Fin n → ZMod 2)) (hS0 : (0 : Fin n → ZMod 2) ∈ S) (hScard : S.card = 2 ^ d)
    (x : Fin n → ZMod 2) (hx : x ≠ 0) :
    ((Finset.univ.filter (fun M : Matrix.GeneralLinearGroup (Fin n) (ZMod 2) =>
        M.inv *ᵥ x ∈ S)).card : ℝ) * ((2 ^ n - 1 : ℕ) : ℝ) =
      (Fintype.card (Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) := by
  let G := Matrix.GeneralLinearGroup (Fin n) (ZMod 2)
  let nz : Finset (Fin n → ZMod 2) := Finset.univ.erase 0
  have hnz_card : nz.card = 2 ^ n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  have hsame : ∀ y ∈ nz,
      (Finset.univ.filter (fun M : G => M.inv *ᵥ y ∈ S)).card =
      (Finset.univ.filter (fun M : G => M.inv *ᵥ x ∈ S)).card := by
    intro y hy
    have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
    obtain ⟨Px, hPx⟩ := gl_zmod2_transitive hn x hx
    obtain ⟨Py, hPy⟩ := gl_zmod2_transitive hn y hy0
    let Q : G := Px * Py⁻¹
    have hQy : Q.val *ᵥ y = x := by
      have hPy' : Py.inv *ᵥ y = Pi.single (⟨0, by omega⟩ : Fin n) 1 := by
        calc Py.inv *ᵥ y = Py.inv *ᵥ (Py.val *ᵥ Pi.single _ 1) := by rw [← hPy]
          _ = (Py.inv * Py.val) *ᵥ Pi.single _ 1 := by rw [Matrix.mulVec_mulVec]
          _ = Pi.single _ 1 := by rw [Py.inv_val, Matrix.one_mulVec]
      change (Px.val * Py.inv) *ᵥ y = x
      rw [← Matrix.mulVec_mulVec, hPy', hPx]
    refine Finset.card_bij (fun M _ => Q * M) ?_ ?_ ?_
    · intro M hM
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hmem := (Finset.mem_filter.mp hM).2
      have heq : (Q * M).inv *ᵥ x = M.inv *ᵥ y := by
        change (M.inv * Q.inv) *ᵥ x = M.inv *ᵥ y
        rw [← hQy, Matrix.mulVec_mulVec, Matrix.mul_assoc, Q.inv_val, Matrix.mul_one]
      rwa [heq]
    · intro M₁ _ M₂ _ h; exact mul_left_cancel h
    · intro N hN
      refine ⟨Q⁻¹ * N, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, mul_inv_cancel_left Q N⟩
      have hmem := (Finset.mem_filter.mp hN).2
      have heq : (Q⁻¹ * N).inv *ᵥ y = N.inv *ᵥ x := by
        change (N.inv * Q.val) *ᵥ y = N.inv *ᵥ x
        rw [← Matrix.mulVec_mulVec, hQy]
      rwa [heq]
  have hdouble : ∑ y ∈ nz, (Finset.univ.filter (fun M : G => M.inv *ᵥ y ∈ S)).card =
      Fintype.card G * (2 ^ d - 1) := by
    have h1 : ∑ y ∈ nz, (Finset.univ.filter (fun M : G => M.inv *ᵥ y ∈ S)).card =
        ∑ M : G, (nz.filter (fun y => M.inv *ᵥ y ∈ S)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [h1]
    have hM_card : ∀ M : G, (nz.filter (fun y => M.inv *ᵥ y ∈ S)).card = 2 ^ d - 1 := by
      intro M
      have hbij : (nz.filter (fun y => M.inv *ᵥ y ∈ S)).card = (S.erase 0).card := by
        refine Finset.card_bij (fun y _ => M.inv *ᵥ y) ?_ ?_ ?_
        · intro y hy
          have hy' := Finset.mem_filter.mp hy
          refine Finset.mem_erase.mpr ⟨?_, hy'.2⟩
          intro h0
          apply (Finset.mem_erase.mp hy'.1).1
          calc y = (M.val * M.inv) *ᵥ y := by rw [M.val_inv, Matrix.one_mulVec]
            _ = M.val *ᵥ (M.inv *ᵥ y) := by rw [← Matrix.mulVec_mulVec]
            _ = 0 := by rw [h0, Matrix.mulVec_zero]
        · intro y₁ _ y₂ _ h
          calc y₁ = (M.val * M.inv) *ᵥ y₁ := by rw [M.val_inv, Matrix.one_mulVec]
            _ = M.val *ᵥ (M.inv *ᵥ y₁) := by rw [← Matrix.mulVec_mulVec]
            _ = M.val *ᵥ (M.inv *ᵥ y₂) := by rw [h]
            _ = (M.val * M.inv) *ᵥ y₂ := by rw [Matrix.mulVec_mulVec]
            _ = y₂ := by rw [M.val_inv, Matrix.one_mulVec]
        · intro s hs
          have hs' := Finset.mem_erase.mp hs
          refine ⟨M.val *ᵥ s, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩, ?_⟩
          · intro h0
            apply hs'.1
            calc s = (M.inv * M.val) *ᵥ s := by rw [M.inv_val, Matrix.one_mulVec]
              _ = M.inv *ᵥ (M.val *ᵥ s) := by rw [← Matrix.mulVec_mulVec]
              _ = 0 := by rw [h0, Matrix.mulVec_zero]
          · rw [Matrix.mulVec_mulVec, M.inv_val, Matrix.one_mulVec]; exact hs'.2
          · rw [Matrix.mulVec_mulVec, M.inv_val, Matrix.one_mulVec]
      rw [hbij, Finset.card_erase_of_mem hS0, hScard]
    simp_rw [hM_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Finset.sum_congr rfl hsame, Finset.sum_const, smul_eq_mul, hnz_card, mul_comm] at hdouble
  have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  exact_mod_cast hdouble

open Classical in
private lemma css_good_erasure_exists {n d₁ d₂ : ℕ} (hn : 1 ≤ n) (hd₂ : d₂ ≤ d₁) (hd₁ : d₁ ≤ n)
    {p δ ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ)
    (hd2_lb : (p + δ) * (n : ℝ) - 1 ≤ (d₂ : ℝ))
    (hd1_ub : (d₁ : ℝ) ≤ (1 - p - 3 * δ) * (n : ℝ))
    (hsmall : 1 / (δ ^ 2 * (n : ℝ)) + 2 / ((2 : ℝ) ^ (Nat.floor (δ * (n : ℝ) / 2) - 1)) < ε)
    (ht_pos : 1 ≤ Nat.floor (δ * (n : ℝ) / 2)) :
    ∃ M : Matrix.GeneralLinearGroup (Fin n) (ZMod 2),
      let S₁ : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun x => ∀ i : Fin n, d₁ ≤ i.val → x i = 0)
      let S₂ : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun x => ∀ i : Fin n, d₂ ≤ i.val → x i = 0)
      let IsGood : Finset (Fin n) → Prop := fun E =>
        (∀ x ∈ S₁, (∀ i : Fin n, i ∉ E → (M.val *ᵥ x) i = 0) → x = 0) ∧
        (∀ z : Fin n → ZMod 2, (∀ w ∈ S₂, z ⬝ᵥ (M.val *ᵥ w) = 0) →
          (∀ i : Fin n, i ∉ E → z i = 0) → z = 0)
      ∑ E ∈ Finset.univ.filter (fun E => ¬IsGood E),
        p ^ E.card * (1 - p) ^ (n - E.card) < ε := by
  classical
  let G := Matrix.GeneralLinearGroup (Fin n) (ZMod 2)
  let S₁ : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun x => ∀ i : Fin n, d₁ ≤ i.val → x i = 0)
  let S₂ : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun x => ∀ i : Fin n, d₂ ≤ i.val → x i = 0)
  let S₂perp : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun x => ∀ i : Fin n, i.val < d₂ → x i = 0)
  have hS_card : ∀ (d : ℕ) (hd : d ≤ n),
      (Finset.univ.filter (fun x : Fin n → ZMod 2 => ∀ i : Fin n, d ≤ i.val → x i = 0)).card = 2 ^ d := by
    intro d hd
    have hbij : (Finset.univ.filter (fun x : Fin n → ZMod 2 => ∀ i : Fin n, d ≤ i.val → x i = 0)).card =
        Fintype.card (Fin d → ZMod 2) := by
      refine Finset.card_bij (fun x _ j => x ⟨j.val, by omega⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro x₁ hx₁ x₂ hx₂ h
        have h1 := (Finset.mem_filter.mp hx₁).2
        have h2 := (Finset.mem_filter.mp hx₂).2
        ext i
        by_cases hi : i.val < d
        · exact congr_fun h ⟨i.val, hi⟩
        · rw [h1 i (by omega), h2 i (by omega)]
      · intro f _
        refine ⟨fun i => if hi : i.val < d then f ⟨i.val, hi⟩ else 0,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [show ¬i.val < d by omega]⟩, ?_⟩
        ext j; simp [j.isLt]
    rw [hbij, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hS₂perp_card : S₂perp.card = 2 ^ (n - d₂) := by
    have hbij : S₂perp.card = Fintype.card (Fin (n - d₂) → ZMod 2) := by
      refine Finset.card_bij (fun x _ j => x ⟨d₂ + j.val, by omega⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro x₁ hx₁ x₂ hx₂ h
        have h1 := (Finset.mem_filter.mp hx₁).2
        have h2 := (Finset.mem_filter.mp hx₂).2
        ext i
        by_cases hi : i.val < d₂
        · rw [h1 i hi, h2 i hi]
        · have hj := congr_fun h ⟨i.val - d₂, by omega⟩
          have heq : (⟨d₂ + (i.val - d₂), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
          rwa [heq] at hj
      · intro f _
        refine ⟨fun i => if hi : i.val < d₂ then 0 else f ⟨i.val - d₂, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [hi]⟩, ?_⟩
        ext j
        have h1 : ¬(d₂ + j.val < d₂) := by omega
        simp only [h1, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
    rw [hbij, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hS₁_card : S₁.card = 2 ^ d₁ := hS_card d₁ hd₁
  have hS₁_0 : (0 : Fin n → ZMod 2) ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩
  have hS₂perp_0 : (0 : Fin n → ZMod 2) ∈ S₂perp :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩
  -- For fixed E and M, characterize bad events via M.inv *ᵥ z ∈ S₁ and M.valᵀ *ᵥ z ∈ S₂perp
  let bad1 : G → Finset (Fin n) → Prop :=
    fun M E => ∃ z : Fin n → ZMod 2, z ≠ 0 ∧ (∀ i, i ∉ E → z i = 0) ∧ M.inv *ᵥ z ∈ S₁
  let bad2 : G → Finset (Fin n) → Prop :=
    fun M E => ∃ z : Fin n → ZMod 2, z ≠ 0 ∧ (∀ i, i ∉ E → z i = 0) ∧ M.valᵀ *ᵥ z ∈ S₂perp
  have hbad_iff : ∀ (M : G) (E : Finset (Fin n)),
      ¬((∀ x ∈ S₁, (∀ i : Fin n, i ∉ E → (M.val *ᵥ x) i = 0) → x = 0) ∧
        (∀ z : Fin n → ZMod 2, (∀ w ∈ S₂, z ⬝ᵥ (M.val *ᵥ w) = 0) →
          (∀ i : Fin n, i ∉ E → z i = 0) → z = 0)) →
      bad1 M E ∨ bad2 M E := by
    intro M E hnot
    by_cases h1 : ∀ x ∈ S₁, (∀ i : Fin n, i ∉ E → (M.val *ᵥ x) i = 0) → x = 0
    · right
      have h2 : ¬∀ z : Fin n → ZMod 2, (∀ w ∈ S₂, z ⬝ᵥ (M.val *ᵥ w) = 0) →
          (∀ i : Fin n, i ∉ E → z i = 0) → z = 0 := fun h => hnot ⟨h1, h⟩
      push Not at h2
      rcases h2 with ⟨z, horth, hsupp, hz0⟩
      refine ⟨z, hz0, hsupp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩⟩
      let ei : Fin n → ZMod 2 := Pi.single i 1
      have hei : ei ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => by
        simp [ei, Pi.single_apply, show j ≠ i by intro he; subst he; omega]⟩
      have hdot := horth ei hei
      have htr : z ⬝ᵥ (M.val *ᵥ ei) = (M.valᵀ *ᵥ z) i := by
        simp only [dotProduct, mulVec, Matrix.transpose_apply, ei, Pi.single_apply, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      rwa [htr] at hdot
    · left
      push Not at h1
      rcases h1 with ⟨x, hxS₁, hsupp, hx0⟩
      refine ⟨M.val *ᵥ x, ?_, hsupp, ?_⟩
      · intro h0; apply hx0
        calc x = (M.inv * M.val) *ᵥ x := by rw [M.inv_val, Matrix.one_mulVec]
          _ = M.inv *ᵥ (M.val *ᵥ x) := by rw [← Matrix.mulVec_mulVec]
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      · rwa [Matrix.mulVec_mulVec, M.inv_val, Matrix.one_mulVec]
  -- Bound the fraction of M ∈ G with bad1 M E ∨ bad2 M E for any E with E.card ≤ (p + δ/2) * n
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  let t : ℕ := Nat.floor (δ * (n : ℝ) / 2) - 1
  have hprob_E : ∀ E : Finset (Fin n), (E.card : ℝ) ≤ (p + δ / 2) * (n : ℝ) →
      ((Finset.univ.filter (fun M : G => bad1 M E ∨ bad2 M E)).card : ℝ) ≤
        (Fintype.card G : ℝ) * (2 / ((2 : ℝ) ^ t)) := by
    intro E hE_le
    let LE : Finset (Fin n → ZMod 2) := (Finset.univ.filter (fun z => ∀ i, i ∉ E → z i = 0)).erase 0
    have hLE_card : (LE.card : ℝ) ≤ (2 : ℝ) ^ E.card := by
      have h1 : (Finset.univ.filter (fun z : Fin n → ZMod 2 => ∀ i, i ∉ E → z i = 0)).card =
          2 ^ E.card := by
        have hbij : (Finset.univ.filter (fun z : Fin n → ZMod 2 => ∀ i, i ∉ E → z i = 0)).card =
            Fintype.card ({i : Fin n // i ∈ E} → ZMod 2) := by
          refine Finset.card_bij (fun z _ i => z i.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro z₁ hz₁ z₂ hz₂ h
            have h1 := (Finset.mem_filter.mp hz₁).2
            have h2 := (Finset.mem_filter.mp hz₂).2
            ext i
            by_cases hi : i ∈ E
            · exact congr_fun h ⟨i, hi⟩
            · rw [h1 i hi, h2 i hi]
          · intro f _
            refine ⟨fun i => if hi : i ∈ E then f ⟨i, hi⟩ else 0,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [hi]⟩, ?_⟩
            ext ⟨i, hi⟩; simp [hi]
        rw [hbij, Fintype.card_fun, ZMod.card, Fintype.card_coe]
      have hle : LE.card ≤ 2 ^ E.card := by
        rw [← h1]; exact Finset.card_erase_le
      exact_mod_cast hle
    have hcnt1 : ((Finset.univ.filter (fun M : G => bad1 M E)).card : ℝ) ≤
        (Fintype.card G : ℝ) * ((2 : ℝ) ^ E.card * ((2 : ℝ) ^ d₁ / (2 : ℝ) ^ n)) := by
      have hunion : (Finset.univ.filter (fun M : G => bad1 M E)).card ≤
          ∑ z ∈ LE, (Finset.univ.filter (fun M : G => M.inv *ᵥ z ∈ S₁)).card := by
        calc (Finset.univ.filter (fun M : G => bad1 M E)).card
            ≤ (LE.biUnion (fun z => Finset.univ.filter (fun M : G => M.inv *ᵥ z ∈ S₁))).card := by
              refine Finset.card_le_card fun M hM => ?_
              rcases (Finset.mem_filter.mp hM).2 with ⟨z, hz0, hsupp, hzS⟩
              exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_erase.mpr ⟨hz0,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp⟩⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzS⟩⟩
          _ ≤ _ := Finset.card_biUnion_le
      have hcast : ((Finset.univ.filter (fun M : G => bad1 M E)).card : ℝ) ≤
          ∑ z ∈ LE, ((Finset.univ.filter (fun M : G => M.inv *ᵥ z ∈ S₁)).card : ℝ) := by
        exact_mod_cast hunion
      have hrat : ((2 ^ d₁ - 1 : ℕ) : ℝ) / ((2 ^ n - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ d₁ / (2 : ℝ) ^ n := by
        have h2n1 : (0 : ℝ) < ((2 ^ n - 1 : ℕ) : ℝ) := by
          have : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
          exact Nat.cast_pos.mpr (by omega)
        rw [div_le_div_iff₀ h2n1 (by positivity)]
        have hle_pow : (2 : ℝ) ^ d₁ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hd₁
        rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_sub Nat.one_le_two_pow]
        push_cast; nlinarith
      have hterm : ∀ z ∈ LE, ((Finset.univ.filter (fun M : G => M.inv *ᵥ z ∈ S₁)).card : ℝ) ≤
          (Fintype.card G : ℝ) * ((2 : ℝ) ^ d₁ / (2 : ℝ) ^ n) := by
        intro z hz
        have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
        have hcnt := gl_zmod2_subspace_hit_count hn hd₁ S₁ hS₁_0 hS₁_card z hz0
        have h2n1 : (0 : ℝ) < ((2 ^ n - 1 : ℕ) : ℝ) := by
          have : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
          exact Nat.cast_pos.mpr (by omega)
        have heq : ((Finset.univ.filter (fun M : G => M.inv *ᵥ z ∈ S₁)).card : ℝ) =
            (Fintype.card G : ℝ) * (((2 ^ d₁ - 1 : ℕ) : ℝ) / ((2 ^ n - 1 : ℕ) : ℝ)) := by
          field_simp [ne_of_gt h2n1]; linarith
        rw [heq]
        exact mul_le_mul_of_nonneg_left hrat (le_of_lt hG_pos)
      calc ((Finset.univ.filter (fun M : G => bad1 M E)).card : ℝ)
          ≤ ∑ _z ∈ LE, (Fintype.card G : ℝ) * ((2 : ℝ) ^ d₁ / (2 : ℝ) ^ n) :=
            le_trans hcast (Finset.sum_le_sum hterm)
        _ = (LE.card : ℝ) * ((Fintype.card G : ℝ) * ((2 : ℝ) ^ d₁ / (2 : ℝ) ^ n)) := by simp
        _ ≤ (2 : ℝ) ^ E.card * ((Fintype.card G : ℝ) * ((2 : ℝ) ^ d₁ / (2 : ℝ) ^ n)) :=
            mul_le_mul_of_nonneg_right hLE_card (by positivity)
        _ = (Fintype.card G : ℝ) * ((2 : ℝ) ^ E.card * ((2 : ℝ) ^ d₁ / (2 : ℝ) ^ n)) := by ring
    -- Similarly for `bad2` via bijection `M ↦ (Mᵀ)⁻¹` on `G`
    have hcnt2 : ((Finset.univ.filter (fun M : G => bad2 M E)).card : ℝ) ≤
        (Fintype.card G : ℝ) * ((2 : ℝ) ^ E.card * ((2 : ℝ) ^ (n - d₂) / (2 : ℝ) ^ n)) := by
      have hunion : (Finset.univ.filter (fun M : G => bad2 M E)).card ≤
          ∑ z ∈ LE, (Finset.univ.filter (fun M : G => M.valᵀ *ᵥ z ∈ S₂perp)).card := by
        calc (Finset.univ.filter (fun M : G => bad2 M E)).card
            ≤ (LE.biUnion (fun z => Finset.univ.filter (fun M : G => M.valᵀ *ᵥ z ∈ S₂perp))).card := by
              refine Finset.card_le_card fun M hM => ?_
              rcases (Finset.mem_filter.mp hM).2 with ⟨z, hz0, hsupp, hzS⟩
              exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_erase.mpr ⟨hz0,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp⟩⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzS⟩⟩
          _ ≤ _ := Finset.card_biUnion_le
      have hcast : ((Finset.univ.filter (fun M : G => bad2 M E)).card : ℝ) ≤
          ∑ z ∈ LE, ((Finset.univ.filter (fun M : G => M.valᵀ *ᵥ z ∈ S₂perp)).card : ℝ) := by
        exact_mod_cast hunion
      have hbij_tr : ∀ z : Fin n → ZMod 2,
          (Finset.univ.filter (fun M : G => M.valᵀ *ᵥ z ∈ S₂perp)).card =
          (Finset.univ.filter (fun M : G => M.inv *ᵥ z ∈ S₂perp)).card := by
        intro z
        let trInv : G → G := fun M =>
          { val := M.invᵀ
            inv := M.valᵀ
            val_inv := by rw [← Matrix.transpose_mul, M.val_inv, Matrix.transpose_one]
            inv_val := by rw [← Matrix.transpose_mul, M.inv_val, Matrix.transpose_one] }
        refine Finset.card_bij (fun M _ => trInv M) ?_ ?_ ?_
        · intro M hM
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hM).2⟩
        · intro M₁ _ M₂ _ h
          have hv : M₁.invᵀ = M₂.invᵀ := congr_arg Units.val h
          have hi : M₁.inv = M₂.inv := Matrix.transpose_injective hv
          exact inv_injective (Units.ext hi)
        · intro N hN
          refine ⟨trInv N, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · change N.invᵀᵀ *ᵥ z ∈ S₂perp
            rw [Matrix.transpose_transpose]
            exact (Finset.mem_filter.mp hN).2
          · ext i j; simp [trInv]
      have hrat : ((2 ^ (n - d₂) - 1 : ℕ) : ℝ) / ((2 ^ n - 1 : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (n - d₂) / (2 : ℝ) ^ n := by
        have h2n1 : (0 : ℝ) < ((2 ^ n - 1 : ℕ) : ℝ) := by
          have : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
          exact Nat.cast_pos.mpr (by omega)
        rw [div_le_div_iff₀ h2n1 (by positivity)]
        have hle_pow : (2 : ℝ) ^ (n - d₂) ≤ (2 : ℝ) ^ n :=
          pow_le_pow_right₀ (by norm_num) (Nat.sub_le n d₂)
        rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_sub Nat.one_le_two_pow]
        push_cast; nlinarith
      have hterm : ∀ z ∈ LE, ((Finset.univ.filter (fun M : G => M.valᵀ *ᵥ z ∈ S₂perp)).card : ℝ) ≤
          (Fintype.card G : ℝ) * ((2 : ℝ) ^ (n - d₂) / (2 : ℝ) ^ n) := by
        intro z hz
        rw [hbij_tr z]
        have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
        have hcnt := gl_zmod2_subspace_hit_count hn (Nat.sub_le n d₂) S₂perp hS₂perp_0 hS₂perp_card z hz0
        have h2n1 : (0 : ℝ) < ((2 ^ n - 1 : ℕ) : ℝ) := by
          have : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
          exact Nat.cast_pos.mpr (by omega)
        have heq : ((Finset.univ.filter (fun M : G => M.inv *ᵥ z ∈ S₂perp)).card : ℝ) =
            (Fintype.card G : ℝ) * (((2 ^ (n - d₂) - 1 : ℕ) : ℝ) / ((2 ^ n - 1 : ℕ) : ℝ)) := by
          field_simp [ne_of_gt h2n1]; linarith
        rw [heq]
        exact mul_le_mul_of_nonneg_left hrat (le_of_lt hG_pos)
      calc ((Finset.univ.filter (fun M : G => bad2 M E)).card : ℝ)
          ≤ ∑ _z ∈ LE, (Fintype.card G : ℝ) * ((2 : ℝ) ^ (n - d₂) / (2 : ℝ) ^ n) :=
            le_trans hcast (Finset.sum_le_sum hterm)
        _ = (LE.card : ℝ) * ((Fintype.card G : ℝ) * ((2 : ℝ) ^ (n - d₂) / (2 : ℝ) ^ n)) := by simp
        _ ≤ (2 : ℝ) ^ E.card * ((Fintype.card G : ℝ) * ((2 : ℝ) ^ (n - d₂) / (2 : ℝ) ^ n)) :=
            mul_le_mul_of_nonneg_right hLE_card (by positivity)
        _ = (Fintype.card G : ℝ) * ((2 : ℝ) ^ E.card * ((2 : ℝ) ^ (n - d₂) / (2 : ℝ) ^ n)) := by ring
    -- Combine hcnt1 and hcnt2, using exponent bounds
    have ht_le : (t : ℝ) ≤ δ * (n : ℝ) / 2 - 1 := by
      have hfl : (Nat.floor (δ * (n : ℝ) / 2) : ℝ) ≤ δ * (n : ℝ) / 2 :=
        Nat.floor_le (by positivity)
      simp only [t, Nat.cast_sub ht_pos, Nat.cast_one]
      linarith
    have hexp1 : E.card + d₁ + t ≤ n := by
      have : ((E.card + d₁ + t : ℕ) : ℝ) ≤ (n : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    have hexp2 : E.card + t ≤ d₂ := by
      have : ((E.card + t : ℕ) : ℝ) ≤ (d₂ : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    have hpow1 : (2 : ℝ) ^ E.card * ((2 : ℝ) ^ d₁ / (2 : ℝ) ^ n) ≤ 1 / (2 : ℝ) ^ t := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add,
        ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hexp1
    have hpow2 : (2 : ℝ) ^ E.card * ((2 : ℝ) ^ (n - d₂) / (2 : ℝ) ^ n) ≤ 1 / (2 : ℝ) ^ t := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add,
        ← pow_add]
      have hle : E.card + (n - d₂) + t ≤ n := by omega
      exact pow_le_pow_right₀ (by norm_num) hle
    have hcard_or : ((Finset.univ.filter (fun M : G => bad1 M E ∨ bad2 M E)).card : ℝ) ≤
        ((Finset.univ.filter (fun M : G => bad1 M E)).card : ℝ) +
        ((Finset.univ.filter (fun M : G => bad2 M E)).card : ℝ) := by
      have : (Finset.univ.filter (fun M : G => bad1 M E ∨ bad2 M E)).card ≤
          (Finset.univ.filter (fun M : G => bad1 M E)).card +
          (Finset.univ.filter (fun M : G => bad2 M E)).card := by
        rw [Finset.filter_or]; exact Finset.card_union_le _ _
      exact_mod_cast this
    have h1 := le_trans hcnt1 (mul_le_mul_of_nonneg_left hpow1 (le_of_lt hG_pos))
    have h2 := le_trans hcnt2 (mul_le_mul_of_nonneg_left hpow2 (le_of_lt hG_pos))
    linarith [show (Fintype.card G : ℝ) * (1 / (2 : ℝ) ^ t) + (Fintype.card G : ℝ) * (1 / (2 : ℝ) ^ t) =
        (Fintype.card G : ℝ) * (2 / (2 : ℝ) ^ t) by ring]
  -- Now average over M ∈ G and bound the tail by Chebyshev!
  let w : Finset (Fin n) → ℝ := fun E => p ^ E.card * (1 - p) ^ (n - E.card)
  have hw_nn : ∀ E, 0 ≤ w E := fun E => mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  have hcheb : ∑ E ∈ Finset.univ.filter (fun E : Finset (Fin n) => (p + δ / 2) * (n : ℝ) < (E.card : ℝ)),
      w E ≤ 1 / (δ ^ 2 * (n : ℝ)) := by
    have hmom := (finset_binomial_moments n p).2.2
    have hstep : (δ * (n : ℝ) / 2) ^ 2 *
        ∑ E ∈ Finset.univ.filter (fun E : Finset (Fin n) => (p + δ / 2) * (n : ℝ) < (E.card : ℝ)), w E ≤
        (n : ℝ) * p * (1 - p) := by
      rw [← hmom, Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun E hE => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun E _ _ =>
          mul_nonneg (sq_nonneg _) (hw_nn E))
      have hgt := (Finset.mem_filter.mp hE).2
      have hsq : (δ * (n : ℝ) / 2) ^ 2 ≤ ((E.card : ℝ) - (n : ℝ) * p) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      exact mul_le_mul_of_nonneg_right hsq (hw_nn E)
    have hp1p : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hden : 0 < (δ * (n : ℝ) / 2) ^ 2 := sq_pos_of_pos (by positivity)
    have hle1 : ∑ E ∈ Finset.univ.filter (fun E : Finset (Fin n) => (p + δ / 2) * (n : ℝ) < (E.card : ℝ)), w E ≤
        ((n : ℝ) / 4) / (δ * (n : ℝ) / 2) ^ 2 := by
      rw [le_div_iff₀ hden, mul_comm]
      nlinarith
    have heq : ((n : ℝ) / 4) / (δ * (n : ℝ) / 2) ^ 2 = 1 / (δ ^ 2 * (n : ℝ)) := by
      field_simp [ne_of_gt hδ, ne_of_gt hn_pos]; ring
    rwa [heq] at hle1
  have havg : ∑ M : G, ∑ E ∈ Finset.univ.filter (fun E => bad1 M E ∨ bad2 M E), w E <
      (Fintype.card G : ℝ) * ε := by
    have hswap : ∑ M : G, ∑ E ∈ Finset.univ.filter (fun E => bad1 M E ∨ bad2 M E), w E =
        ∑ E : Finset (Fin n), ((Finset.univ.filter (fun M : G => bad1 M E ∨ bad2 M E)).card : ℝ) * w E := by
      simp only [Finset.sum_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, Finset.sum_mul, ite_mul, one_mul, zero_mul]
      exact Finset.sum_comm
    rw [hswap]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun E : Finset (Fin n) => (p + δ / 2) * (n : ℝ) < (E.card : ℝ))]
    have h1 : ∑ E ∈ Finset.univ.filter (fun E : Finset (Fin n) => (p + δ / 2) * (n : ℝ) < (E.card : ℝ)),
        ((Finset.univ.filter (fun M : G => bad1 M E ∨ bad2 M E)).card : ℝ) * w E ≤
        (Fintype.card G : ℝ) * (1 / (δ ^ 2 * (n : ℝ))) := by
      calc _ ≤ ∑ E ∈ Finset.univ.filter (fun E : Finset (Fin n) => (p + δ / 2) * (n : ℝ) < (E.card : ℝ)),
            (Fintype.card G : ℝ) * w E := by
              refine Finset.sum_le_sum fun E _ => mul_le_mul_of_nonneg_right ?_ (hw_nn E)
              exact_mod_cast (Finset.card_filter_le Finset.univ _)
        _ = (Fintype.card G : ℝ) * ∑ E ∈ Finset.univ.filter
            (fun E : Finset (Fin n) => (p + δ / 2) * (n : ℝ) < (E.card : ℝ)), w E :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hcheb (le_of_lt hG_pos)
    have h2 : ∑ E ∈ Finset.univ.filter (fun E : Finset (Fin n) => ¬(p + δ / 2) * (n : ℝ) < (E.card : ℝ)),
        ((Finset.univ.filter (fun M : G => bad1 M E ∨ bad2 M E)).card : ℝ) * w E ≤
        (Fintype.card G : ℝ) * (2 / (2 : ℝ) ^ t) := by
      calc _ ≤ ∑ E ∈ Finset.univ.filter (fun E : Finset (Fin n) => ¬(p + δ / 2) * (n : ℝ) < (E.card : ℝ)),
            ((Fintype.card G : ℝ) * (2 / (2 : ℝ) ^ t)) * w E := by
              refine Finset.sum_le_sum fun E hE => mul_le_mul_of_nonneg_right ?_ (hw_nn E)
              have hle : (E.card : ℝ) ≤ (p + δ / 2) * (n : ℝ) := not_lt.mp (Finset.mem_filter.mp hE).2
              exact hprob_E E hle
        _ ≤ ∑ E : Finset (Fin n), ((Fintype.card G : ℝ) * (2 / (2 : ℝ) ^ t)) * w E :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun E _ _ =>
            mul_nonneg (by positivity) (hw_nn E)
        _ = (Fintype.card G : ℝ) * (2 / (2 : ℝ) ^ t) * ∑ E : Finset (Fin n), w E :=
          (Finset.mul_sum _ _ _).symm
        _ = (Fintype.card G : ℝ) * (2 / (2 : ℝ) ^ t) := by
          rw [(finset_binomial_moments n p).1, mul_one]
    nlinarith
  have hex_M : ∃ M : G, ∑ E ∈ Finset.univ.filter (fun E => bad1 M E ∨ bad2 M E), w E < ε := by
    by_contra hall; push Not at hall
    have hge : (Fintype.card G : ℝ) * ε ≤
        ∑ M : G, ∑ E ∈ Finset.univ.filter (fun E => bad1 M E ∨ bad2 M E), w E := by
      calc (Fintype.card G : ℝ) * ε = ∑ _M : G, ε := by simp
        _ ≤ _ := Finset.sum_le_sum fun M _ => hall M
    linarith
  rcases hex_M with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun E _ _ => hw_nn E) hM
  intro E hE
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad_iff M E (Finset.mem_filter.mp hE).2⟩

/-! ### CSS code subspace and exact erasure recovery decoder -/

open Classical in
private lemma css_erasure_recovery {n d₁ d₂ : ℕ} (hd₂ : d₂ ≤ d₁) (hd₁ : d₁ ≤ n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (M : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    {ε : ℝ}
    (hbad : ∑ E ∈ Finset.univ.filter (fun E : Finset (Fin n) =>
        ¬((∀ x : Fin n → ZMod 2, (∀ i : Fin n, d₁ ≤ i.val → x i = 0) →
            (∀ i : Fin n, i ∉ E → (M.val *ᵥ x) i = 0) → x = 0) ∧
          (∀ z : Fin n → ZMod 2, (∀ w : Fin n → ZMod 2, (∀ i : Fin n, d₂ ≤ i.val → w i = 0) →
            z ⬝ᵥ (M.val *ᵥ w) = 0) → (∀ i : Fin n, i ∉ E → z i = 0) → z = 0))),
        p ^ E.card * (1 - p) ^ (n - E.card) < ε) :
    ∃ (V : Submodule ℂ ((Fin n → Fin 2) → ℂ)) (D : Op (Fin n → Fin 3) (Fin n → Fin 2)),
      Module.finrank ℂ V = 2 ^ (d₁ - d₂) ∧ IsChannel D ∧
      ∀ ψ ∈ V, IsUnitVec ψ → 1 - ε < expect ψ ((D ∘ tensorPow n (erasureChannel p)) (proj ψ)) := by
  classical
  let toZ2 : (Fin n → Fin 2) ≃ (Fin n → ZMod 2) := Equiv.refl _
  let S₂ : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun w => ∀ i : Fin n, d₂ ≤ i.val → w i = 0)
  let U : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun u =>
    (∀ i : Fin n, i.val < d₂ → u i = 0) ∧ (∀ i : Fin n, d₁ ≤ i.val → u i = 0))
  have hS₂_card : S₂.card = 2 ^ d₂ := by
    have hbij : S₂.card = Fintype.card (Fin d₂ → ZMod 2) := by
      refine Finset.card_bij (fun x _ j => x ⟨j.val, by omega⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro x₁ hx₁ x₂ hx₂ h
        have h1 := (Finset.mem_filter.mp hx₁).2; have h2 := (Finset.mem_filter.mp hx₂).2
        ext i; by_cases hi : i.val < d₂
        · exact congr_fun h ⟨i.val, hi⟩
        · rw [h1 i (by omega), h2 i (by omega)]
      · intro f _
        refine ⟨fun i => if hi : i.val < d₂ then f ⟨i.val, hi⟩ else 0,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [show ¬i.val < d₂ by omega]⟩, ?_⟩
        ext j; simp [j.isLt]
    rw [hbij, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hU_card : U.card = 2 ^ (d₁ - d₂) := by
    have hbij : U.card = Fintype.card (Fin (d₁ - d₂) → ZMod 2) := by
      refine Finset.card_bij (fun u _ j => u ⟨d₂ + j.val, by omega⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro u₁ hu₁ u₂ hu₂ h
        have h1 := (Finset.mem_filter.mp hu₁).2; have h2 := (Finset.mem_filter.mp hu₂).2
        ext i
        by_cases hlt : i.val < d₂
        · rw [h1.1 i hlt, h2.1 i hlt]
        · by_cases hge : d₁ ≤ i.val
          · rw [h1.2 i hge, h2.2 i hge]
          · have hj := congr_fun h ⟨i.val - d₂, by omega⟩
            have heq : (⟨d₂ + (i.val - d₂), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
            rwa [heq] at hj
      · intro f _
        refine ⟨fun i => if h : d₂ ≤ i.val ∧ i.val < d₁ then f ⟨i.val - d₂, by omega⟩ else 0,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun i hi => by simp [show ¬(d₂ ≤ i.val ∧ i.val < d₁) by omega],
            fun i hi => by simp [show ¬(d₂ ≤ i.val ∧ i.val < d₁) by omega]⟩⟩, ?_⟩
        ext j
        have h1 : d₂ ≤ d₂ + j.val ∧ d₂ + j.val < d₁ := by omega
        dsimp only
        rw [dif_pos h1]
        congr 1; exact Fin.ext (by dsimp; omega)
    rw [hbij, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hM_inj : Function.Injective (fun v : Fin n → ZMod 2 => M.val *ᵥ v) := by
    intro v₁ v₂ h
    dsimp only at h
    calc v₁ = (M.inv * M.val) *ᵥ v₁ := by rw [M.inv_val, Matrix.one_mulVec]
      _ = M.inv *ᵥ (M.val *ᵥ v₁) := by rw [← Matrix.mulVec_mulVec]
      _ = M.inv *ᵥ (M.val *ᵥ v₂) := by rw [h]
      _ = (M.inv * M.val) *ᵥ v₂ := by rw [Matrix.mulVec_mulVec]
      _ = v₂ := by rw [M.inv_val, Matrix.one_mulVec]
  have huw_inj : ∀ u₁ ∈ U, ∀ w₁ ∈ S₂, ∀ u₂ ∈ U, ∀ w₂ ∈ S₂,
      M.val *ᵥ (u₁ + w₁) = M.val *ᵥ (u₂ + w₂) → u₁ = u₂ ∧ w₁ = w₂ := by
    intro u₁ hu₁ w₁ hw₁ u₂ hu₂ w₂ hw₂ h
    have heq := hM_inj h
    have h1u := (Finset.mem_filter.mp hu₁).2; have h2u := (Finset.mem_filter.mp hu₂).2
    have h1w := (Finset.mem_filter.mp hw₁).2; have h2w := (Finset.mem_filter.mp hw₂).2
    constructor
    · ext i
      by_cases hi : i.val < d₂
      · rw [h1u.1 i hi, h2u.1 i hi]
      · have h' := congr_fun heq i
        simp only [Pi.add_apply, h1w i (by omega), h2w i (by omega), add_zero] at h'
        exact h'
    · ext i
      by_cases hi : i.val < d₂
      · have h' := congr_fun heq i
        simp only [Pi.add_apply, h1u.1 i hi, h2u.1 i hi, zero_add] at h'
        exact h'
      · rw [h1w i (by omega), h2w i (by omega)]
  -- Coset basis states φ u for u ∈ U
  let normS₂ : ℂ := ((Real.sqrt (2 ^ d₂) : ℝ) : ℂ)⁻¹
  let φ : U → (Fin n → Fin 2) → ℂ := fun u x =>
    if ∃ w ∈ S₂, M.val *ᵥ (u.1 + w) = toZ2 x then normS₂ else 0
  have hφ_ortho : ∀ u₁ u₂ : U, star (φ u₁) ⬝ᵥ φ u₂ = if u₁ = u₂ then 1 else 0 := by
    intro u₁ u₂
    by_cases heq : u₁ = u₂
    · subst heq
      rw [if_pos rfl]
      simp only [dotProduct, Pi.star_apply, φ]
      have hterm : ∀ x : Fin n → Fin 2,
          star (if ∃ w ∈ S₂, M.val *ᵥ (u₁.1 + w) = toZ2 x then normS₂ else 0) *
            (if ∃ w ∈ S₂, M.val *ᵥ (u₁.1 + w) = toZ2 x then normS₂ else 0) =
          if ∃ w ∈ S₂, M.val *ᵥ (u₁.1 + w) = toZ2 x then ((2 : ℂ) ^ d₂)⁻¹ else 0 := by
        intro x
        split_ifs
        · simp only [normS₂, star_inv₀, Complex.star_def, Complex.conj_ofReal]
          rw [← mul_inv]
          congr 1; norm_cast; exact Real.mul_self_sqrt (by positivity)
        · simp
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcnt : (Finset.univ.filter (fun x : Fin n → Fin 2 =>
          ∃ w ∈ S₂, M.val *ᵥ (u₁.1 + w) = toZ2 x)).card = 2 ^ d₂ := by
        rw [← hS₂_card]
        refine Finset.card_bij (fun x hx => Classical.choose (Finset.mem_filter.mp hx).2) ?_ ?_ ?_
        · intro x hx; exact (Classical.choose_spec (Finset.mem_filter.mp hx).2).1
        · intro x₁ hx₁ x₂ hx₂ h
          have s1 := Classical.choose_spec (Finset.mem_filter.mp hx₁).2
          have s2 := Classical.choose_spec (Finset.mem_filter.mp hx₂).2
          apply toZ2.injective; rw [← s1.2, ← s2.2, h]
        · intro w hw
          refine ⟨toZ2.symm (M.val *ᵥ (u₁.1 + w)),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w, hw, by simp⟩⟩, ?_⟩
          have s := Classical.choose_spec (⟨w, hw, by simp⟩ : ∃ w' ∈ S₂, M.val *ᵥ (u₁.1 + w') = M.val *ᵥ (u₁.1 + w))
          exact (huw_inj u₁.1 u₁.2 _ s.1 u₁.1 u₁.2 w hw s.2).2
      rw [hcnt]; push_cast
      exact mul_inv_cancel₀ (pow_ne_zero d₂ two_ne_zero)
    · rw [if_neg heq]
      refine Finset.sum_eq_zero fun x _ => ?_
      simp only [Pi.star_apply, φ]
      split_ifs with h1 h2
      · rcases h1 with ⟨w₁, hw₁, e1⟩
        rcases h2 with ⟨w₂, hw₂, e2⟩
        have := (huw_inj u₁.1 u₁.2 w₁ hw₁ u₂.1 u₂.2 w₂ hw₂ (e1.trans e2.symm)).1
        exact absurd (Subtype.ext this) heq
      · simp
      · simp
      · simp
  let V : Submodule ℂ ((Fin n → Fin 2) → ℂ) := Submodule.span ℂ (Set.range φ)
  have hφ_li : LinearIndependent ℂ φ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg u
    have hdot : star (φ u) ⬝ᵥ (∑ v : U, g v • φ v) = 0 := by rw [hg]; simp
    rw [dotProduct_sum] at hdot
    have hterm : ∀ v : U, star (φ u) ⬝ᵥ (g v • φ v) = if u = v then g u else 0 := by
      intro v
      rw [dotProduct_smul, smul_eq_mul, hφ_ortho u v]
      by_cases huv : u = v <;> simp [huv]
    simp_rw [hterm] at hdot
    simpa using hdot
  have hV_dim : Module.finrank ℂ V = 2 ^ (d₁ - d₂) := by
    rw [finrank_span_eq_card hφ_li, Fintype.card_coe, hU_card]
  -- Good erasure patterns
  let IsGood : Finset (Fin n) → Prop := fun E =>
    (∀ x : Fin n → ZMod 2, (∀ i : Fin n, d₁ ≤ i.val → x i = 0) →
      (∀ i : Fin n, i ∉ E → (M.val *ᵥ x) i = 0) → x = 0) ∧
    (∀ z : Fin n → ZMod 2, (∀ w : Fin n → ZMod 2, (∀ i : Fin n, d₂ ≤ i.val → w i = 0) →
      z ⬝ᵥ (M.val *ᵥ w) = 0) → (∀ i : Fin n, i ∉ E → z i = 0) → z = 0)
  let GoodE : Finset (Finset (Fin n)) := Finset.univ.filter IsGood
  -- Key property of any good E: restriction of M(S₂) to E is surjective, with fibers of size 2^(d₂ - |E|)
  have hgood_fiber : ∀ E ∈ GoodE, ∀ u : U, ∀ y : {i : Fin n // i ∈ E} → ZMod 2,
      (S₂.filter (fun w => ∀ i : {i : Fin n // i ∈ E}, (M.val *ᵥ (u.1 + w)) i.1 = y i)).card *
        2 ^ E.card = 2 ^ d₂ := by
    intro E hE u y
    have ⟨_, hE2⟩ := (Finset.mem_filter.mp hE).2
    -- Linear map π : (Fin d₂ → ZMod 2) → ({i // i ∈ E} → ZMod 2) is surjective
    let embedS₂ : (Fin d₂ → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
      { toFun := fun f i => if hi : i.val < d₂ then f ⟨i.val, hi⟩ else 0
        map_add' := fun f g => by ext i; by_cases hi : i.val < d₂ <;> simp [hi]
        map_smul' := fun c f => by ext i; by_cases hi : i.val < d₂ <;> simp [hi] }
    let π : (Fin d₂ → ZMod 2) →ₗ[ZMod 2] ({i : Fin n // i ∈ E} → ZMod 2) :=
      { toFun := fun f i => (M.val *ᵥ embedS₂ f) i.1
        map_add' := fun f g => by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun c f => by ext i; simp [Matrix.mulVec_smul] }
    have hπ_surj : Function.Surjective π := by
      by_contra hns
      have hlt : LinearMap.range π < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro htop; apply hns; intro v
        have : v ∈ LinearMap.range π := by rw [htop]; trivial
        exact this
      obtain ⟨f, hf_ne, hf_ker⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range π) hlt
      let z : Fin n → ZMod 2 := fun i => if hi : i ∈ E then f (Pi.single ⟨i, hi⟩ 1) else 0
      have hz_supp : ∀ i, i ∉ E → z i = 0 := fun i hi => by simp [z, hi]
      have hz_orth : ∀ w : Fin n → ZMod 2, (∀ i : Fin n, d₂ ≤ i.val → w i = 0) →
          z ⬝ᵥ (M.val *ᵥ w) = 0 := by
        intro w hw
        let g : Fin d₂ → ZMod 2 := fun j => w ⟨j.val, by omega⟩
        have hwg : embedS₂ g = w := by
          ext i; by_cases hi : i.val < d₂
          · simp [embedS₂, g, hi]
          · simp [embedS₂, hi, hw i (by omega)]
        have hdot : z ⬝ᵥ (M.val *ᵥ w) = f (π g) := by
          rw [← hwg]
          have hv : π g = ∑ i : {i : Fin n // i ∈ E}, (π g i) • Pi.single i (1 : ZMod 2) := by
            ext j; simp [Finset.sum_apply, Pi.single_apply]
          conv_rhs => rw [hv, map_sum]
          simp only [map_smul, smul_eq_mul, dotProduct, z]
          have hsub : ∑ i : Fin n, (if hi : i ∈ E then f (Pi.single ⟨i, hi⟩ 1) else 0) *
              (M.val *ᵥ embedS₂ g) i =
              ∑ i : {i : Fin n // i ∈ E}, f (Pi.single i 1) * π g i := by
            rw [← Finset.sum_subset (Finset.subset_univ E)]
            · rw [← Finset.sum_attach E]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [i.2, π]
            · intro i _ hi; simp [hi]
          rw [hsub]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hdot]
        exact hf_ker ⟨g, rfl⟩
      have hz0 := hE2 z hz_orth hz_supp
      apply hf_ne
      refine LinearMap.ext fun v => ?_
      have hv : v = ∑ i : {i : Fin n // i ∈ E}, (v i) • Pi.single i (1 : ZMod 2) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, smul_eq_mul]
      have hzi := congr_fun hz0 i.1
      simp only [z, i.2, ↓reduceDIte, Pi.zero_apply] at hzi
      rw [hzi, mul_zero]
    -- Every fiber of `w ↦ (M.val *ᵥ (u.1 + w))|_E` over `y` is a coset of `K = ker(π)`
    let fib : ({i : Fin n // i ∈ E} → ZMod 2) → Finset (Fin n → ZMod 2) :=
      fun y' => S₂.filter (fun w => ∀ i : {i : Fin n // i ∈ E}, (M.val *ᵥ (u.1 + w)) i.1 = y' i)
    have hfib_eq : ∀ y₁ y₂ : {i : Fin n // i ∈ E} → ZMod 2, (fib y₁).card = (fib y₂).card := by
      intro y₁ y₂
      obtain ⟨f₁, hf₁⟩ := hπ_surj (fun i => y₁ i - (M.val *ᵥ u.1) i.1)
      obtain ⟨f₂, hf₂⟩ := hπ_surj (fun i => y₂ i - (M.val *ᵥ u.1) i.1)
      let Δ : Fin n → ZMod 2 := embedS₂ (f₂ - f₁)
      have hΔS₂ : ∀ w ∈ S₂, w + Δ ∈ S₂ := fun w hw =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by
          have hw0 := (Finset.mem_filter.mp hw).2 i hi
          simp [Δ, embedS₂, show ¬i.val < d₂ by omega, hw0]⟩
      have hΔ_E : ∀ i : {i : Fin n // i ∈ E}, (M.val *ᵥ Δ) i.1 = y₂ i - y₁ i := by
        intro i
        have h1 := congr_fun hf₁ i; have h2 := congr_fun hf₂ i
        simp only [π, LinearMap.coe_mk, AddHom.coe_mk] at h1 h2
        have hlin : (M.val *ᵥ Δ) i.1 = (M.val *ᵥ embedS₂ f₂) i.1 - (M.val *ᵥ embedS₂ f₁) i.1 := by
          simp [Δ, map_sub, Matrix.mulVec_sub]
        rw [hlin, h1, h2]; ring
      refine Finset.card_bij (fun w _ => w + Δ) ?_ ?_ ?_
      · intro w hw
        have hw' := Finset.mem_filter.mp hw
        refine Finset.mem_filter.mpr ⟨hΔS₂ w hw'.1, fun i => ?_⟩
        have hadd : (M.val *ᵥ (u.1 + (w + Δ))) i.1 = (M.val *ᵥ (u.1 + w)) i.1 + (M.val *ᵥ Δ) i.1 := by
          rw [← add_assoc, Matrix.mulVec_add]; rfl
        rw [hadd, hw'.2 i, hΔ_E i]; ring
      · intro w₁ _ w₂ _ h; exact add_right_cancel h
      · intro w hw
        have hw' := Finset.mem_filter.mp hw
        have hw_sub : w - Δ ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by
          have hw0 := (Finset.mem_filter.mp hw'.1).2 i hi
          simp [Δ, embedS₂, show ¬i.val < d₂ by omega, hw0]⟩
        refine ⟨w - Δ, Finset.mem_filter.mpr ⟨hw_sub, fun i => ?_⟩, sub_add_cancel w Δ⟩
        have hsub : (M.val *ᵥ (u.1 + (w - Δ))) i.1 = (M.val *ᵥ (u.1 + w)) i.1 - (M.val *ᵥ Δ) i.1 := by
          rw [← add_sub_assoc, Matrix.mulVec_sub]; rfl
        rw [hsub, hw'.2 i, hΔ_E i]; ring
    have hsum_fib : ∑ y' : ({i : Fin n // i ∈ E} → ZMod 2), (fib y').card = S₂.card := by
      have hpart : S₂ = Finset.univ.biUnion fib := by
        ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fib, Finset.mem_filter]
        exact ⟨fun hw => ⟨fun i => (M.val *ᵥ (u.1 + w)) i.1, hw, fun _ => rfl⟩,
          fun ⟨_, hw, _⟩ => hw⟩
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset ({i : Fin n // i ∈ E} → ZMod 2))) fib := by
        intro y₁ _ y₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro w h1 h2
        apply hne; ext i
        rw [← (Finset.mem_filter.mp h1).2 i, ← (Finset.mem_filter.mp h2).2 i]
      conv_rhs => rw [hpart, Finset.card_biUnion hdisj]
    rw [Finset.sum_congr rfl (fun y' _ => hfib_eq y' y), Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_coe, smul_eq_mul, mul_comm, hS₂_card] at hsum_fib
    exact hsum_fib
  -- Define orthonormal block vectors `wVec E u y : (Fin n → Fin 3) → ℂ` for good E
  let fibCard : Finset (Fin n) → ℕ := fun E => 2 ^ d₂ / 2 ^ E.card
  let wVec : (E : Finset (Fin n)) → U → ({i : Fin n // i ∈ E} → ZMod 2) → (Fin n → Fin 3) → ℂ :=
    fun E u y z =>
      if (∀ i : Fin n, z i = 2 ↔ i ∈ E) ∧
         (∃ w ∈ S₂, (∀ i : {i : Fin n // i ∈ E}, (M.val *ᵥ (u.1 + w)) i.1 = y i) ∧
           (∀ i : Fin n, i ∉ E → ((M.val *ᵥ (u.1 + w)) i).val = (z i : ℕ))) then
        ((Real.sqrt (fibCard E) : ℝ) : ℂ)⁻¹
      else 0
  -- Check that good E implies `fibCard E * 2 ^ E.card = 2 ^ d₂` (and hence `0 < fibCard E`)
  have hgood_fibCard : ∀ E ∈ GoodE, fibCard E * 2 ^ E.card = 2 ^ d₂ := by
    intro E hE
    have hU_ne : U.Nonempty := by rw [← Finset.card_pos, hU_card]; positivity
    rcases hU_ne with ⟨u0, hu0⟩
    have hmul := hgood_fiber E hE ⟨u0, hu0⟩ (fun _ => 0)
    have hdiv : 2 ^ E.card ∣ 2 ^ d₂ := ⟨_, hmul.symm.trans (mul_comm _ _)⟩
    exact Nat.div_mul_cancel hdiv
  -- Check orthonormality of `wVec E u y` across ALL `(E ∈ GoodE, u : U, y : E → ZMod 2)`!
  let GoodIdx := Σ (E : GoodE), U × ({i : Fin n // i ∈ E.1} → ZMod 2)
  have hwVec_ortho : ∀ (p q : GoodIdx),
      star (wVec p.1.1 p.2.1 p.2.2) ⬝ᵥ wVec q.1.1 q.2.1 q.2.2 = if p = q then 1 else 0 := by
    intro p q
    by_cases hpq : p = q
    · subst hpq
      rcases p with ⟨⟨E₁, hE₁⟩, u₁, y₁⟩
      rw [if_pos rfl]
      simp only [dotProduct, Pi.star_apply, wVec]
      have hfc_pos : 0 < fibCard E₁ := by
        have hmul := hgood_fibCard E₁ hE₁
        by_contra h0; have : fibCard E₁ = 0 := by omega
        rw [this, zero_mul] at hmul; exact absurd hmul (ne_of_lt (by positivity))
      have hterm : ∀ z : Fin n → Fin 3,
          star (if (∀ i, z i = 2 ↔ i ∈ E₁) ∧ ∃ w ∈ S₂,
              (∀ i : {i // i ∈ E₁}, (M.val *ᵥ (u₁.1 + w)) i.1 = y₁ i) ∧
              (∀ i, i ∉ E₁ → ((M.val *ᵥ (u₁.1 + w)) i).val = (z i : ℕ))
            then ((Real.sqrt (fibCard E₁) : ℝ) : ℂ)⁻¹ else 0) *
          (if (∀ i, z i = 2 ↔ i ∈ E₁) ∧ ∃ w ∈ S₂,
              (∀ i : {i // i ∈ E₁}, (M.val *ᵥ (u₁.1 + w)) i.1 = y₁ i) ∧
              (∀ i, i ∉ E₁ → ((M.val *ᵥ (u₁.1 + w)) i).val = (z i : ℕ))
            then ((Real.sqrt (fibCard E₁) : ℝ) : ℂ)⁻¹ else 0) =
          if (∀ i, z i = 2 ↔ i ∈ E₁) ∧ ∃ w ∈ S₂,
              (∀ i : {i // i ∈ E₁}, (M.val *ᵥ (u₁.1 + w)) i.1 = y₁ i) ∧
              (∀ i, i ∉ E₁ → ((M.val *ᵥ (u₁.1 + w)) i).val = (z i : ℕ))
            then ((fibCard E₁ : ℂ))⁻¹ else 0 := by
        intro z; split_ifs
        · simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
          rw [← mul_inv]; congr 1; norm_cast; exact Real.mul_self_sqrt (Nat.cast_nonneg _)
        · simp
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      -- Count `z` matching the predicate: it bijects with the fiber `S₂.filter ...` of size `fibCard E₁`!
      have hE1_inj := (Finset.mem_filter.mp hE₁).2.1
      have hcnt : (Finset.univ.filter (fun z : Fin n → Fin 3 =>
          (∀ i, z i = 2 ↔ i ∈ E₁) ∧ ∃ w ∈ S₂,
            (∀ i : {i // i ∈ E₁}, (M.val *ᵥ (u₁.1 + w)) i.1 = y₁ i) ∧
            (∀ i, i ∉ E₁ → ((M.val *ᵥ (u₁.1 + w)) i).val = (z i : ℕ)))).card = fibCard E₁ := by
        have hfib_c : (S₂.filter (fun w => ∀ i : {i // i ∈ E₁}, (M.val *ᵥ (u₁.1 + w)) i.1 = y₁ i)).card =
            fibCard E₁ := by
          have h1 := hgood_fiber E₁ hE₁ u₁ y₁
          have h2 := hgood_fibCard E₁ hE₁
          exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ E₁.card) (h1.trans h2.symm)
        rw [← hfib_c]
        refine Finset.card_bij (fun z hz => Classical.choose (Finset.mem_filter.mp hz).2.2) ?_ ?_ ?_
        · intro z hz
          have hs := Classical.choose_spec (Finset.mem_filter.mp hz).2.2
          exact Finset.mem_filter.mpr ⟨hs.1, hs.2.1⟩
        · intro z₁ hz₁ z₂ hz₂ hw_eq
          have h1 := (Finset.mem_filter.mp hz₁).2
          have h2 := (Finset.mem_filter.mp hz₂).2
          have s1 := Classical.choose_spec h1.2
          have s2 := Classical.choose_spec h2.2
          ext i
          by_cases hi : i ∈ E₁
          · rw [(h1.1 i).mpr hi, (h2.1 i).mpr hi]
          · have e1 := s1.2.2 i hi
            have e2 := s2.2.2 i hi
            rw [hw_eq] at e1; omega
        · intro w hw
          have hw' := Finset.mem_filter.mp hw
          let z : Fin n → Fin 3 := fun i =>
            if i ∈ E₁ then 2 else ⟨((M.val *ᵥ (u₁.1 + w)) i).val, by
              have := ZMod.val_lt ((M.val *ᵥ (u₁.1 + w)) i); omega⟩
          have hz_cond : (∀ i, z i = 2 ↔ i ∈ E₁) ∧ ∃ w' ∈ S₂,
              (∀ i : {i // i ∈ E₁}, (M.val *ᵥ (u₁.1 + w')) i.1 = y₁ i) ∧
              (∀ i, i ∉ E₁ → ((M.val *ᵥ (u₁.1 + w')) i).val = (z i : ℕ)) := by
            refine ⟨fun i => ?_, w, hw'.1, hw'.2, fun i hi => by simp [z, hi]⟩
            by_cases hi : i ∈ E₁
            · simp [z, hi]
            · simp only [z, hi, ↓reduceIte, iff_false]
              intro heq
              have h1 : ((M.val *ᵥ (u₁.1 + w)) i).val = 2 := by simpa using congr_arg Fin.val heq
              have h2 : ((M.val *ᵥ (u₁.1 + w)) i).val < 2 := ZMod.val_lt _
              omega
          refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_cond⟩, ?_⟩
          have hs := Classical.choose_spec hz_cond.2
          set w' := Classical.choose hz_cond.2
          have hdiff_S₁ : ∀ i : Fin n, d₁ ≤ i.val → (w' - w) i = 0 := fun i hi => by
            have h1 := (Finset.mem_filter.mp hs.1).2 i (by omega)
            have h2 := (Finset.mem_filter.mp hw'.1).2 i (by omega)
            simp [h1, h2]
          have hdiff_E : ∀ i : Fin n, i ∉ E₁ → (M.val *ᵥ (w' - w)) i = 0 := by
            intro i hi
            have e1 := hs.2.2 i hi
            have e2 : ((M.val *ᵥ (u₁.1 + w)) i).val = (z i : ℕ) := by simp [z, hi]
            have hval : (M.val *ᵥ (u₁.1 + w')) i = (M.val *ᵥ (u₁.1 + w)) i :=
              ZMod.val_injective 2 (e1.trans e2.symm)
            have hsub : M.val *ᵥ (w' - w) = M.val *ᵥ (u₁.1 + w') - M.val *ᵥ (u₁.1 + w) := by
              rw [← Matrix.mulVec_sub]; congr 1; abel
            rw [hsub]; simp [hval]
          exact sub_eq_zero.mp (hE1_inj (w' - w) hdiff_S₁ hdiff_E)
      rw [hcnt]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt hfc_pos))
    · rw [if_neg hpq]
      rcases p with ⟨⟨E₁, hE₁⟩, u₁, y₁⟩
      rcases q with ⟨⟨E₂, hE₂⟩, u₂, y₂⟩
      refine Finset.sum_eq_zero fun z _ => ?_
      simp only [Pi.star_apply, wVec]
      split_ifs with h1 h2
      · exfalso; apply hpq
        have hEeq : E₁ = E₂ := by ext i; rw [← h1.1 i, h2.1 i]
        subst hEeq
        rcases h1.2 with ⟨w₁, hw₁, hy₁, hz₁⟩
        rcases h2.2 with ⟨w₂, hw₂, hy₂, hz₂⟩
        have hE1_inj := (Finset.mem_filter.mp hE₁).2.1
        have hdiff_S₁ : ∀ i : Fin n, d₁ ≤ i.val → ((u₁.1 + w₁) - (u₂.1 + w₂)) i = 0 := fun i hi => by
          have a1 := (Finset.mem_filter.mp u₁.2).2.2 i hi
          have a2 := (Finset.mem_filter.mp u₂.2).2.2 i hi
          have b1 := (Finset.mem_filter.mp hw₁).2 i (by omega)
          have b2 := (Finset.mem_filter.mp hw₂).2 i (by omega)
          simp [a1, a2, b1, b2]
        have hdiff_E : ∀ i : Fin n, i ∉ E₁ → (M.val *ᵥ ((u₁.1 + w₁) - (u₂.1 + w₂))) i = 0 := by
          intro i hi
          have hval : (M.val *ᵥ (u₁.1 + w₁)) i = (M.val *ᵥ (u₂.1 + w₂)) i :=
            ZMod.val_injective 2 ((hz₁ i hi).trans (hz₂ i hi).symm)
          rw [Matrix.mulVec_sub]; simp [hval]
        have heq_sum : u₁.1 + w₁ = u₂.1 + w₂ := sub_eq_zero.mp (hE1_inj _ hdiff_S₁ hdiff_E)
        have ⟨hu_eq, hw_eq⟩ := huw_inj u₁.1 u₁.2 w₁ hw₁ u₂.1 u₂.2 w₂ hw₂ (congr_arg (M.val *ᵥ ·) heq_sum)
        have hu_sub : u₁ = u₂ := Subtype.ext hu_eq
        subst hu_sub; subst hw_eq
        have hy_eq : y₁ = y₂ := by ext i; rw [← hy₁ i, hy₂ i]
        subst hy_eq; rfl
      · simp
      · simp
      · simp
  -- Build decoder channel D with Kraus ops K_{E, y} = ∑ u, |φ u⟩⟨wVec E u y| plus completion
  let RecIdx := Σ (E : GoodE), ({i : Fin n // i ∈ E.1} → ZMod 2)
  let Krec : RecIdx → Matrix (Fin n → Fin 2) (Fin n → Fin 3) ℂ :=
    fun r => ∑ u : U, vecMulVec (φ u) (star (wVec r.1.1 u r.2))
  let Q : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ :=
    ∑ p : GoodIdx, proj (wVec p.1.1 p.2.1 p.2.2)
  have hKrec_sum : ∑ r : RecIdx, (Krec r)ᴴ * Krec r = Q := by
    have hvmv : ∀ (u₁ u₂ : (Fin n → Fin 2) → ℂ) (v₁ v₂ : (Fin n → Fin 3) → ℂ),
        (vecMulVec u₁ (star v₁))ᴴ * vecMulVec u₂ (star v₂) =
        (star u₁ ⬝ᵥ u₂) • vecMulVec v₁ (star v₂) := by
      intro u₁ u₂ v₁ v₂
      ext z₁ z₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vecMulVec_apply, Matrix.smul_apply,
        Pi.star_apply, star_mul', star_star, dotProduct, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hterm : ∀ r : RecIdx, (Krec r)ᴴ * Krec r = ∑ u : U, proj (wVec r.1.1 u r.2) := by
      intro r
      simp only [Krec, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [Finset.sum_eq_single u₁]
      · rw [hvmv, hφ_ortho u₁ u₁, if_pos rfl, one_smul]; rfl
      · intro u₂ _ hu; rw [hvmv, hφ_ortho u₂ u₁, if_neg hu, zero_smul]
      · intro h; exact absurd (Finset.mem_univ u₁) h
    simp_rw [hterm]
    change ∑ r : RecIdx, ∑ u : U, proj (wVec r.1.1 u r.2) =
      ∑ p : GoodIdx, proj (wVec p.1.1 p.2.1 p.2.2)
    rw [Fintype.sum_sigma, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hQH : Qᴴ = Q := by
    simp only [Q, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun p _ => (proj_isHermitian _).eq
  have hQsq : Q * Q = Q := by
    simp only [Q, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p]
    · rw [proj_mul_proj, hwVec_ortho p p, if_pos rfl]; simp [proj]
    · intro q _ hq; rw [proj_mul_proj, hwVec_ortho q p, if_neg hq]; simp
    · intro h; exact absurd (Finset.mem_univ p) h
  let e₀ : (Fin n → Fin 2) → ℂ := fun x => if x = fun _ => 0 then 1 else 0
  have he₀ : star e₀ ⬝ᵥ e₀ = 1 := by simp [dotProduct, e₀]
  let Krest : (Fin n → Fin 3) → Matrix (Fin n → Fin 2) (Fin n → Fin 3) ℂ :=
    fun b x z => e₀ x * (1 - Q) b z
  have hKrest_sum : ∑ b : Fin n → Fin 3, (Krest b)ᴴ * Krest b = 1 - Q := by
    have h1Q : (1 - Q)ᴴ * (1 - Q) = 1 - Q := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQH, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hQsq]
      abel
    rw [← h1Q]
    ext z₁ z₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [Krest, star_mul']
    refine Finset.sum_congr rfl fun b _ => ?_
    calc ∑ x, star (e₀ x) * star ((1 - Q) b z₁) * (e₀ x * (1 - Q) b z₂)
        = (star e₀ ⬝ᵥ e₀) * (star ((1 - Q) b z₁) * (1 - Q) b z₂) := by
          simp only [dotProduct, Pi.star_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ = star ((1 - Q) b z₁) * (1 - Q) b z₂ := by rw [he₀, one_mul]
  let TotIdx := RecIdx ⊕ (Fin n → Fin 3)
  let eTot := (Fintype.equivFin TotIdx).symm
  let Ktot : TotIdx → Matrix (Fin n → Fin 2) (Fin n → Fin 3) ℂ := fun idx =>
    match idx with
    | Sum.inl r => Krec r
    | Sum.inr b => Krest b
  let D : Op (Fin n → Fin 3) (Fin n → Fin 2) := fun X =>
    ∑ k : Fin (Fintype.card TotIdx), Ktot (eTot k) * X * (Ktot (eTot k))ᴴ
  have hD : IsChannel D := by
    refine ⟨_, fun k => Ktot (eTot k), fun _ => rfl, ?_⟩
    rw [Equiv.sum_comp eTot (fun idx => (Ktot idx)ᴴ * Ktot idx), Fintype.sum_sum_type]
    simp only [Ktot, hKrec_sum, hKrest_sum, add_sub_cancel]
  -- Evaluate `expect ψ ((D ∘ tensorPow n (erasureChannel p)) (proj ψ))` for any unit ψ ∈ V
  refine ⟨V, D, hV_dim, hD, fun ψ hψ hψ_unit => ?_⟩
  -- Expand ψ = ∑ u : U, α u • φ u with ∑ |α u|^2 = 1
  let α : U → ℂ := fun u => star (φ u) ⬝ᵥ ψ
  have hψ_exp : ψ = ∑ u : U, α u • φ u := by
    have hmem : ψ ∈ Submodule.span ℂ (Set.range φ) := hψ
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    rcases hmem with ⟨c, hc⟩
    have hc_eq : ∀ u : U, c u = α u := by
      intro u
      have hdot : star (φ u) ⬝ᵥ ψ = star (φ u) ⬝ᵥ (c.sum fun a b => b • φ a) := by rw [hc]
      rw [Finsupp.sum_fintype c (fun i a => a • φ i) (fun _ => zero_smul _ _), dotProduct_sum] at hdot
      have hterm : ∀ v : U, star (φ u) ⬝ᵥ (c v • φ v) = if u = v then c u else 0 := by
        intro v; rw [dotProduct_smul, smul_eq_mul, hφ_ortho u v]
        by_cases huv : u = v <;> simp [huv]
      simp_rw [hterm] at hdot
      simpa [α] using hdot.symm
    rw [← hc, Finsupp.sum_fintype c (fun i a => a • φ i) (fun _ => zero_smul _ _)]
    exact Finset.sum_congr rfl fun u _ => by rw [hc_eq u]
  have hα_norm : ∑ u : U, ((Complex.normSq (α u) : ℝ) : ℂ) = 1 := by
    have h1 : star ψ ⬝ᵥ ψ = 1 := hψ_unit
    conv_lhs at h1 => rw [hψ_exp]
    simp only [star_sum, star_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
      dotProduct_smul, smul_eq_mul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single u]
    · rw [hφ_ortho u u, if_pos rfl, mul_one, Complex.star_def, Complex.mul_conj]
    · intro v _ hvu; rw [hφ_ortho v u, if_neg hvu]; simp
    · intro h; exact absurd (Finset.mem_univ u) h
  -- Lower bound `expect ψ (D (tensorPow n (erasureChannel p) (proj ψ)))` by restricting to `Krec`
  set σ : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ := tensorPow n (erasureChannel p) (proj ψ)
  have hσ_psd : σ.PosSemidef := by
    have hchan := isChannel_tensorPow n (erasureChannel_isChannel hp0 hp1)
    obtain ⟨mC, KC, hKC_eq, _⟩ := hchan
    rw [show σ = ∑ i : Fin mC, KC i * proj ψ * (KC i)ᴴ from hKC_eq (proj ψ)]
    refine posSemidef_sum Finset.univ _ fun i _ => ?_
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · change (KC i * proj ψ * (KC i)ᴴ)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        (proj_isHermitian ψ).eq, Matrix.mul_assoc]
    · have hdot : star v ⬝ᵥ ((KC i * proj ψ * (KC i)ᴴ) *ᵥ v) =
          star ((KC i)ᴴ *ᵥ v) ⬝ᵥ (proj ψ *ᵥ ((KC i)ᴴ *ᵥ v)) := by
        simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          star_sum, star_mul', star_star, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        calc ∑ x, ∑ y, ∑ p, ∑ q, star (v x) * (KC i x q * proj ψ q p * star (KC i y p) * v y)
            = ∑ x, ∑ q, ∑ y, ∑ p, star (v x) * (KC i x q * proj ψ q p * star (KC i y p) * v y) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              trans ∑ y, ∑ q, ∑ p, star (v x) * (KC i x q * proj ψ q p * star (KC i y p) * v y)
              · exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
              · exact Finset.sum_comm
          _ = ∑ q, ∑ p, ∑ y, ∑ x, KC i x q * star (v x) * (proj ψ q p * (star (KC i y p) * v y)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => ?_
              trans ∑ x, ∑ p, ∑ y, star (v x) * (KC i x q * proj ψ q p * star (KC i y p) * v y)
              · exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
      rw [hdot]; exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp (proj_posSemidef ψ)).2 _
  have hD_ge : ∑ r : RecIdx, (star ψ ⬝ᵥ ((Krec r * σ * (Krec r)ᴴ) *ᵥ ψ)).re ≤
      expect ψ (D σ) := by
    unfold expect
    simp only [D, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    rw [Equiv.sum_comp eTot (fun idx => (star ψ ⬝ᵥ ((Ktot idx * σ * (Ktot idx)ᴴ) *ᵥ ψ)).re),
      Fintype.sum_sum_type]
    simp only [Ktot, le_add_iff_nonneg_right]
    refine Finset.sum_nonneg fun b _ => ?_
    have hdot : star ψ ⬝ᵥ ((Krest b * σ * (Krest b)ᴴ) *ᵥ ψ) =
        star ((Krest b)ᴴ *ᵥ ψ) ⬝ᵥ (σ *ᵥ ((Krest b)ᴴ *ᵥ ψ)) := by
      simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        star_sum, star_mul', star_star, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      calc ∑ x, ∑ y, ∑ p, ∑ q, star (ψ x) * (Krest b x q * σ q p * star (Krest b y p) * ψ y)
          = ∑ x, ∑ q, ∑ y, ∑ p, star (ψ x) * (Krest b x q * σ q p * star (Krest b y p) * ψ y) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            trans ∑ y, ∑ q, ∑ p, star (ψ x) * (Krest b x q * σ q p * star (Krest b y p) * ψ y)
            · exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
            · exact Finset.sum_comm
        _ = ∑ q, ∑ p, ∑ y, ∑ x, Krest b x q * star (ψ x) * (σ q p * (star (Krest b y p) * ψ y)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            trans ∑ x, ∑ p, ∑ y, star (ψ x) * (Krest b x q * σ q p * star (Krest b y p) * ψ y)
            · exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
    rw [hdot]
    exact (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hσ_psd).2 _)).1
  -- Compute each recovery term `(star ψ ⬝ᵥ ((Krec ⟨E, y⟩ * σ * (Krec ⟨E, y⟩)ᴴ) *ᵥ ψ)).re`!
  have hrec_eval : ∀ (E : GoodE) (y : {i : Fin n // i ∈ E.1} → ZMod 2),
      star ψ ⬝ᵥ ((Krec ⟨E, y⟩ * σ * (Krec ⟨E, y⟩)ᴴ) *ᵥ ψ) =
        ((p ^ E.1.card * (1 - p) ^ (n - E.1.card) / (2 : ℝ) ^ E.1.card : ℝ) : ℂ) := by
    intro ⟨E, hE⟩ y
    let vEy : (Fin n → Fin 3) → ℂ := ∑ u : U, α u • wVec E u y
    have hKψ : (Krec ⟨⟨E, hE⟩, y⟩)ᴴ *ᵥ ψ = vEy := by
      rw [show (Krec ⟨⟨E, hE⟩, y⟩)ᴴ = ∑ u : U, (vecMulVec (φ u) (star (wVec E u y)))ᴴ by
        simp only [Krec, Matrix.conjTranspose_sum], Matrix.sum_mulVec]
      ext z
      simp only [mulVec, dotProduct, Matrix.conjTranspose_apply, vecMulVec_apply, Pi.star_apply,
        star_mul', star_star, vEy, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, α]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hquad : star ψ ⬝ᵥ ((Krec ⟨⟨E, hE⟩, y⟩ * σ * (Krec ⟨⟨E, hE⟩, y⟩)ᴴ) *ᵥ ψ) =
        star vEy ⬝ᵥ (σ *ᵥ vEy) := by
      rw [← hKψ]
      simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        star_sum, star_mul', star_star, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      calc ∑ x, ∑ y', ∑ p', ∑ q',
            star (ψ x) * (Krec ⟨⟨E, hE⟩, y⟩ x q' * σ q' p' * star (Krec ⟨⟨E, hE⟩, y⟩ y' p') * ψ y')
          = ∑ x, ∑ q', ∑ y', ∑ p',
            star (ψ x) * (Krec ⟨⟨E, hE⟩, y⟩ x q' * σ q' p' * star (Krec ⟨⟨E, hE⟩, y⟩ y' p') * ψ y') := by
            refine Finset.sum_congr rfl fun x _ => ?_
            trans ∑ y', ∑ q', ∑ p',
              star (ψ x) * (Krec ⟨⟨E, hE⟩, y⟩ x q' * σ q' p' * star (Krec ⟨⟨E, hE⟩, y⟩ y' p') * ψ y')
            · exact Finset.sum_congr rfl fun y' _ => Finset.sum_comm
            · exact Finset.sum_comm
        _ = ∑ q', ∑ p', ∑ y', ∑ x,
            Krec ⟨⟨E, hE⟩, y⟩ x q' * star (ψ x) *
              (σ q' p' * (star (Krec ⟨⟨E, hE⟩, y⟩ y' p') * ψ y')) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q' _ => ?_
            trans ∑ x, ∑ p', ∑ y',
              star (ψ x) * (Krec ⟨⟨E, hE⟩, y⟩ x q' * σ q' p' * star (Krec ⟨⟨E, hE⟩, y⟩ y' p') * ψ y')
            · exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p' _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun x _ => by ring
    rw [hquad]
    -- Compute `σ z₁ z₂` on the support of `vEy` (where `z₁ i = 2 ↔ i ∈ E` and `z₂ i = 2 ↔ i ∈ E`):
    have hvEy_supp : ∀ z : Fin n → Fin 3, vEy z ≠ 0 → ∀ i : Fin n, z i = 2 ↔ i ∈ E := by
      intro z hz
      by_contra hnot
      apply hz
      simp only [vEy, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wVec]
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [if_neg (by tauto), mul_zero]
    -- Helper to glue `z` on `Eᶜ` with `wE` on `E`
    let glueE : (Fin n → Fin 3) → ({i : Fin n // i ∈ E} → Fin 2) → (Fin n → Fin 2) :=
      fun z wE i =>
        if hi : i ∈ E then wE ⟨i, hi⟩
        else if hlt : (z i : ℕ) < 2 then ⟨(z i : ℕ), hlt⟩
        else 0
    -- Expand `σ = tensorPow n (erasureChannel p) (proj ψ)` on `z₁, z₂` with erasure set `E`!
    have hσ_block : ∀ z₁ z₂ : Fin n → Fin 3,
        (∀ i, z₁ i = 2 ↔ i ∈ E) → (∀ i, z₂ i = 2 ↔ i ∈ E) →
        σ z₁ z₂ = ((p ^ E.card * (1 - p) ^ (n - E.card) : ℝ) : ℂ) *
          ∑ wE : {i : Fin n // i ∈ E} → Fin 2,
            ψ (glueE z₁ wE) * star (ψ (glueE z₂ wE)) := by
      intro z₁ z₂ hz₁ hz₂
      simp only [σ, tensorPow_apply, proj, vecMulVec_apply, Pi.star_apply]
      simp_rw [erasureChannel_single]
      have hz1_lt : ∀ i : Fin n, i ∉ E → (z₁ i : ℕ) < 2 := by
        intro i hi
        have hne : z₁ i ≠ 2 := fun h => hi ((hz₁ i).mp h)
        have hlt := (z₁ i).isLt
        omega
      have hz2_lt : ∀ i : Fin n, i ∉ E → (z₂ i : ℕ) < 2 := by
        intro i hi
        have hne : z₂ i ≠ 2 := fun h => hi ((hz₂ i).mp h)
        have hlt := (z₂ i).isLt
        omega
      let x₁Ec : {i : Fin n // i ∉ E} → Fin 2 := fun i => ⟨(z₁ i.1 : ℕ), hz1_lt i.1 i.2⟩
      let x₂Ec : {i : Fin n // i ∉ E} → Fin 2 := fun i => ⟨(z₂ i.1 : ℕ), hz2_lt i.1 i.2⟩
      have hprod_eval : ∀ x y : Fin n → Fin 2,
          (∏ i : Fin n,
            (if z₁ i = 2 ∧ z₂ i = 2 then (if x i = y i then (p : ℂ) else 0)
             else if (z₁ i : ℕ) = (x i : ℕ) ∧ (z₂ i : ℕ) = (y i : ℕ) then ((1 - p : ℝ) : ℂ)
             else 0)) =
          if (∀ i : Fin n, if hi : i ∈ E then x i = y i
              else x i = x₁Ec ⟨i, hi⟩ ∧ y i = x₂Ec ⟨i, hi⟩) then
            ((p ^ E.card * (1 - p) ^ (n - E.card) : ℝ) : ℂ)
          else 0 := by
        intro x y
        by_cases hcond : ∀ i : Fin n, if hi : i ∈ E then x i = y i
            else x i = x₁Ec ⟨i, hi⟩ ∧ y i = x₂Ec ⟨i, hi⟩
        · rw [if_pos hcond, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ E)]
          have h1 : ∏ i ∈ Finset.univ.filter (· ∈ E),
              (if z₁ i = 2 ∧ z₂ i = 2 then (if x i = y i then (p : ℂ) else 0)
               else if (z₁ i : ℕ) = (x i : ℕ) ∧ (z₂ i : ℕ) = (y i : ℕ) then ((1 - p : ℝ) : ℂ)
               else 0) = (p : ℂ) ^ E.card := by
            have hfeq : Finset.univ.filter (· ∈ E) = E := by ext i; simp
            rw [hfeq]
            calc ∏ i ∈ E, _ = ∏ _i ∈ E, (p : ℂ) := by
                  refine Finset.prod_congr rfl fun i hi => ?_
                  have hci := hcond i
                  simp only [hi, ↓reduceDIte] at hci
                  rw [if_pos ⟨(hz₁ i).mpr hi, (hz₂ i).mpr hi⟩, if_pos hci]
              _ = (p : ℂ) ^ E.card := Finset.prod_const _
          have h2 : ∏ i ∈ Finset.univ.filter (fun i => i ∉ E),
              (if z₁ i = 2 ∧ z₂ i = 2 then (if x i = y i then (p : ℂ) else 0)
               else if (z₁ i : ℕ) = (x i : ℕ) ∧ (z₂ i : ℕ) = (y i : ℕ) then ((1 - p : ℝ) : ℂ)
               else 0) = ((1 - p : ℝ) : ℂ) ^ (n - E.card) := by
            have hfeq : Finset.univ.filter (fun i => i ∉ E) = Eᶜ := by ext i; simp
            rw [hfeq]
            calc ∏ i ∈ Eᶜ, _ = ∏ _i ∈ Eᶜ, ((1 - p : ℝ) : ℂ) := by
                  refine Finset.prod_congr rfl fun i hi => ?_
                  have hni : i ∉ E := Finset.mem_compl.mp hi
                  have hci := hcond i
                  simp only [hni, ↓reduceDIte] at hci
                  have hz1_ne : z₁ i ≠ 2 := fun h => hni ((hz₁ i).mp h)
                  have hux : (z₁ i : ℕ) = (x i : ℕ) := by rw [hci.1]
                  have hvy : (z₂ i : ℕ) = (y i : ℕ) := by rw [hci.2]
                  rw [if_neg (by tauto), if_pos ⟨hux, hvy⟩]
              _ = ((1 - p : ℝ) : ℂ) ^ Eᶜ.card := Finset.prod_const _
              _ = ((1 - p : ℝ) : ℂ) ^ (n - E.card) := by rw [Finset.card_compl, Fintype.card_fin]
          rw [h1, h2]; push_cast; ring
        · rw [if_neg hcond]
          push Not at hcond
          rcases hcond with ⟨i, hi⟩
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          by_cases hmi : i ∈ E
          · simp only [hmi, ↓reduceDIte] at hi
            rw [if_pos ⟨(hz₁ i).mpr hmi, (hz₂ i).mpr hmi⟩, if_neg hi]
          · simp only [hmi, ↓reduceDIte] at hi
            have hz1_ne : z₁ i ≠ 2 := fun h => hmi ((hz₁ i).mp h)
            rw [if_neg (by tauto), if_neg]
            intro ⟨hux, hvy⟩
            exact hi ⟨Fin.ext hux.symm, Fin.ext hvy.symm⟩
      simp_rw [hprod_eval, mul_ite, mul_zero]
      let splitE : (Fin n → Fin 2) ≃ ({i : Fin n // i ∈ E} → Fin 2) × ({i : Fin n // i ∉ E} → Fin 2) :=
        { toFun := fun x => (fun i => x i.1, fun i => x i.1)
          invFun := fun p i => if hi : i ∈ E then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
          left_inv := fun x => by funext i; by_cases hi : i ∈ E <;> simp [hi]
          right_inv := fun ⟨a, b⟩ => by
            ext ⟨i, hi⟩
            · simp [hi]
            · simp [hi] }
      rw [← splitE.symm.sum_comp]
      simp_rw [← splitE.symm.sum_comp]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun wE _ => ?_
      rw [Finset.sum_eq_single x₁Ec]
      · rw [Finset.sum_eq_single wE]
        · rw [Finset.sum_eq_single x₂Ec]
          · rw [if_pos]
            · have hgl1 : splitE.symm (wE, x₁Ec) = glueE z₁ wE := by
                funext i; by_cases hi : i ∈ E
                · simp [splitE, glueE, hi]
                · dsimp only [splitE, Equiv.coe_fn_symm_mk, glueE, x₁Ec]
                  rw [dif_neg hi, dif_neg hi, dif_pos (hz1_lt i hi)]
              have hgl2 : splitE.symm (wE, x₂Ec) = glueE z₂ wE := by
                funext i; by_cases hi : i ∈ E
                · simp [splitE, glueE, hi]
                · dsimp only [splitE, Equiv.coe_fn_symm_mk, glueE, x₂Ec]
                  rw [dif_neg hi, dif_neg hi, dif_pos (hz2_lt i hi)]
              rw [hgl1, hgl2]; ring
            · intro i; by_cases hi : i ∈ E <;> simp [splitE, hi]
          · intro b _ hb
            rw [if_neg]; intro hcond; apply hb
            funext ⟨i, hni⟩
            have := hcond i
            simp only [hni, ↓reduceDIte, splitE, Equiv.coe_fn_symm_mk] at this
            exact this.2
          · intro h0; exact absurd (Finset.mem_univ x₂Ec) h0
        · intro wE' _ hwE'
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [if_neg]; intro hcond; apply hwE'
          funext ⟨i, hi⟩
          have := hcond i
          simp only [hi, ↓reduceDIte, splitE, Equiv.coe_fn_symm_mk] at this
          exact this.symm
        · intro h0; exact absurd (Finset.mem_univ wE) h0
      · intro a _ ha
        refine Finset.sum_eq_zero fun wE' _ => Finset.sum_eq_zero fun b _ => ?_
        rw [if_neg]; intro hcond; apply ha
        funext ⟨i, hni⟩
        have := hcond i
        simp only [hni, ↓reduceDIte, splitE, Equiv.coe_fn_symm_mk] at this
        exact this.1
      · intro h0; exact absurd (Finset.mem_univ x₁Ec) h0
    -- Restrict `star vEy ⬝ᵥ (σ *ᵥ vEy)` to `SE = {z | ∀ i, z i = 2 ↔ i ∈ E}`
    let SE : Finset (Fin n → Fin 3) := Finset.univ.filter (fun z => ∀ i, z i = 2 ↔ i ∈ E)
    have hdot_SE : star vEy ⬝ᵥ (σ *ᵥ vEy) =
        ((p ^ E.card * (1 - p) ^ (n - E.card) : ℝ) : ℂ) *
          ∑ wE : {i : Fin n // i ∈ E} → Fin 2,
            (∑ z₁ ∈ SE, star (vEy z₁) * ψ (glueE z₁ wE)) *
            star (∑ z₂ ∈ SE, star (vEy z₂) * ψ (glueE z₂ wE)) := by
      simp only [dotProduct, mulVec, Pi.star_apply]
      have h1 : ∑ z₁ : Fin n → Fin 3, star (vEy z₁) * ∑ z₂ : Fin n → Fin 3, σ z₁ z₂ * vEy z₂ =
          ∑ z₁ ∈ SE, ∑ z₂ ∈ SE, star (vEy z₁) * σ z₁ z₂ * vEy z₂ := by
        rw [← Finset.sum_subset (Finset.subset_univ SE)]
        · refine Finset.sum_congr rfl fun z₁ _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ SE)]
          · exact Finset.sum_congr rfl fun z₂ _ => by ring
          · intro z₂ _ hz₂
            have h0 : vEy z₂ = 0 := by
              by_contra hne
              exact hz₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvEy_supp z₂ hne⟩)
            simp [h0]
        · intro z₁ _ hz₁
          have h0 : vEy z₁ = 0 := by
            by_contra hne
            exact hz₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvEy_supp z₁ hne⟩)
          simp [h0]
      rw [h1]
      have hterm : ∀ z₁ ∈ SE, ∀ z₂ ∈ SE,
          star (vEy z₁) * σ z₁ z₂ * vEy z₂ =
          ((p ^ E.card * (1 - p) ^ (n - E.card) : ℝ) : ℂ) *
            ∑ wE : {i : Fin n // i ∈ E} → Fin 2,
              (star (vEy z₁) * ψ (glueE z₁ wE)) * star (star (vEy z₂) * ψ (glueE z₂ wE)) := by
        intro z₁ hz₁ z₂ hz₂
        rw [hσ_block z₁ z₂ (Finset.mem_filter.mp hz₁).2 (Finset.mem_filter.mp hz₂).2,
          Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun wE _ => ?_
        rw [star_mul', star_star]; ring
      calc ∑ z₁ ∈ SE, ∑ z₂ ∈ SE, star (vEy z₁) * σ z₁ z₂ * vEy z₂
          = ∑ z₁ ∈ SE, ∑ z₂ ∈ SE, ((p ^ E.card * (1 - p) ^ (n - E.card) : ℝ) : ℂ) *
              ∑ wE : {i : Fin n // i ∈ E} → Fin 2,
                (star (vEy z₁) * ψ (glueE z₁ wE)) * star (star (vEy z₂) * ψ (glueE z₂ wE)) :=
            Finset.sum_congr rfl fun z₁ hz₁ => Finset.sum_congr rfl fun z₂ hz₂ => hterm z₁ hz₁ z₂ hz₂
        _ = ((p ^ E.card * (1 - p) ^ (n - E.card) : ℝ) : ℂ) *
              ∑ z₁ ∈ SE, ∑ z₂ ∈ SE, ∑ wE : {i : Fin n // i ∈ E} → Fin 2,
                (star (vEy z₁) * ψ (glueE z₁ wE)) * star (star (vEy z₂) * ψ (glueE z₂ wE)) := by
            simp_rw [← Finset.mul_sum]
        _ = ((p ^ E.card * (1 - p) ^ (n - E.card) : ℝ) : ℂ) *
              ∑ wE : {i : Fin n // i ∈ E} → Fin 2,
                (∑ z₁ ∈ SE, star (vEy z₁) * ψ (glueE z₁ wE)) *
                star (∑ z₂ ∈ SE, star (vEy z₂) * ψ (glueE z₂ wE)) := by
            congr 1
            trans ∑ z₁ ∈ SE, ∑ wE : {i : Fin n // i ∈ E} → Fin 2, ∑ z₂ ∈ SE,
                (star (vEy z₁) * ψ (glueE z₁ wE)) * star (star (vEy z₂) * ψ (glueE z₂ wE))
            · exact Finset.sum_congr rfl fun z₁ _ => Finset.sum_comm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun wE _ => ?_
            rw [star_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun z₁ _ => (Finset.mul_sum _ _ _).symm
    -- Evaluate the inner overlap `∑ z ∈ SE, star (vEy z) * ψ (glueE z wE)` for every `wE`!
    have hE1_inj := (Finset.mem_filter.mp hE).2.1
    have hfc_mul : fibCard E * 2 ^ E.card = 2 ^ d₂ := hgood_fibCard E hE
    have hfc_pos : 0 < fibCard E := by
      by_contra h0; have : fibCard E = 0 := by omega
      rw [this, zero_mul] at hfc_mul; exact absurd hfc_mul (ne_of_lt (by positivity))
    have hoverlap : ∀ wE : {i : Fin n // i ∈ E} → Fin 2,
        ∑ z ∈ SE, star (vEy z) * ψ (glueE z wE) =
          if (fun i => (wE i : ZMod 2)) = y then ((Real.sqrt (2 ^ E.card) : ℝ) : ℂ)⁻¹ else 0 := by
      intro wE
      have hexpand : ∑ z ∈ SE, star (vEy z) * ψ (glueE z wE) =
          ∑ u₁ : U, ∑ u₂ : U, star (α u₁) * α u₂ *
            ∑ z ∈ SE, star (wVec E u₁ y z) * φ u₂ (glueE z wE) := by
        have hstep : ∀ z ∈ SE, star (vEy z) * ψ (glueE z wE) =
            ∑ u₁ : U, ∑ u₂ : U, star (α u₁) * α u₂ * (star (wVec E u₁ y z) * φ u₂ (glueE z wE)) := by
          intro z _
          conv_lhs => rw [hψ_exp]
          simp only [vEy, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul',
            Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => by ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u₁ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u₂ _ => (Finset.mul_sum _ _ _).symm
      rw [hexpand]
      have hJ : ∀ u₁ u₂ : U,
          ∑ z ∈ SE, star (wVec E u₁ y z) * φ u₂ (glueE z wE) =
            if u₁ = u₂ ∧ (fun i => (wE i : ZMod 2)) = y then
              ((Real.sqrt (2 ^ E.card) : ℝ) : ℂ)⁻¹
            else 0 := by
        intro u₁ u₂
        by_cases hcond : u₁ = u₂ ∧ (fun i => (wE i : ZMod 2)) = y
        · rcases hcond with ⟨rfl, hy_eq⟩
          rw [if_pos ⟨rfl, hy_eq⟩]
          have hterm : ∀ z ∈ SE,
              star (wVec E u₁ y z) * φ u₁ (glueE z wE) =
                star (wVec E u₁ y z) * wVec E u₁ y z *
                  (((Real.sqrt (fibCard E) : ℝ) : ℂ) * normS₂) := by
            intro z hz
            have hzE := (Finset.mem_filter.mp hz).2
            simp only [wVec, φ]
            by_cases hw : ∃ w ∈ S₂,
                (∀ i : {i // i ∈ E}, (M.val *ᵥ (u₁.1 + w)) i.1 = y i) ∧
                (∀ i : Fin n, i ∉ E → ((M.val *ᵥ (u₁.1 + w)) i).val = (z i : ℕ))
            · have hφ1 : ∃ w ∈ S₂, M.val *ᵥ (u₁.1 + w) = toZ2 (glueE z wE) := by
                rcases hw with ⟨w, hwS, hwE, hwEc⟩
                refine ⟨w, hwS, ?_⟩
                ext i
                change (M.val *ᵥ (u₁.1 + w)) i = glueE z wE i
                by_cases hi : i ∈ E
                · have h1 := hwE ⟨i, hi⟩
                  have h2 := congr_fun hy_eq ⟨i, hi⟩
                  dsimp only [glueE]; rw [dif_pos hi]
                  exact h1.trans h2.symm
                · have hne : z i ≠ 2 := fun h => hi ((hzE i).mp h)
                  have hlt : (z i : ℕ) < 2 := by have := (z i).isLt; omega
                  dsimp only [glueE]; rw [dif_neg hi, dif_pos hlt]
                  exact ZMod.val_injective 2 (hwEc i hi)
              rw [if_pos ⟨hzE, hw⟩, if_pos hφ1]
              have hsq_ne : ((Real.sqrt (fibCard E) : ℝ) : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hfc_pos)))
              field_simp [hsq_ne]
            · rw [if_neg (fun h => hw h.2)]; simp
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
          have hsum_one : ∑ z ∈ SE, star (wVec E u₁ y z) * wVec E u₁ y z = 1 := by
            have hnorm := hwVec_ortho ⟨⟨E, hE⟩, u₁, y⟩ ⟨⟨E, hE⟩, u₁, y⟩
            rw [if_pos rfl] at hnorm
            rw [← hnorm]
            simp only [dotProduct, Pi.star_apply]
            refine Finset.sum_subset (Finset.subset_univ SE) fun z _ hz => ?_
            have h0 : wVec E u₁ y z = 0 := by
              simp only [wVec]
              rw [if_neg]
              intro h; exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩)
            simp [h0]
          rw [hsum_one, one_mul]
          simp only [normS₂]
          have hsqrt_rel : Real.sqrt (2 ^ d₂) = Real.sqrt (fibCard E) * Real.sqrt (2 ^ E.card) := by
            rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
            congr 1; exact_mod_cast hfc_mul.symm
          have hsq1 : ((Real.sqrt (fibCard E) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hfc_pos)))
          have hsq2 : ((Real.sqrt (2 ^ E.card) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
          rw [hsqrt_rel, Complex.ofReal_mul]
          field_simp [hsq1, hsq2]
        · rw [if_neg hcond]
          refine Finset.sum_eq_zero fun z hz => ?_
          have hzE := (Finset.mem_filter.mp hz).2
          simp only [wVec, φ]
          split_ifs with h1 h2
          · exfalso; apply hcond
            rcases h1.2 with ⟨w₁, hw₁, hy₁, hz₁⟩
            rcases h2 with ⟨w₂, hw₂, hgl⟩
            have hdiff_S₁ : ∀ i : Fin n, d₁ ≤ i.val → ((u₁.1 + w₁) - (u₂.1 + w₂)) i = 0 := fun i hi => by
              have a1 := (Finset.mem_filter.mp u₁.2).2.2 i hi
              have a2 := (Finset.mem_filter.mp u₂.2).2.2 i hi
              have b1 := (Finset.mem_filter.mp hw₁).2 i (by omega)
              have b2 := (Finset.mem_filter.mp hw₂).2 i (by omega)
              simp [a1, a2, b1, b2]
            have hdiff_E : ∀ i : Fin n, i ∉ E → (M.val *ᵥ ((u₁.1 + w₁) - (u₂.1 + w₂))) i = 0 := by
              intro i hi
              have hne : z i ≠ 2 := fun h => hi ((hzE i).mp h)
              have hlt : (z i : ℕ) < 2 := by have := (z i).isLt; omega
              have hv2 : ((M.val *ᵥ (u₂.1 + w₂)) i).val = (z i : ℕ) := by
                have hgl_i : (M.val *ᵥ (u₂.1 + w₂)) i = glueE z wE i := congr_fun hgl i
                dsimp only [glueE] at hgl_i
                rw [dif_neg hi, dif_pos hlt] at hgl_i
                rw [hgl_i]; rfl
              have hval : (M.val *ᵥ (u₁.1 + w₁)) i = (M.val *ᵥ (u₂.1 + w₂)) i :=
                ZMod.val_injective 2 ((hz₁ i hi).trans hv2.symm)
              rw [Matrix.mulVec_sub]; simp [hval]
            have heq_sum : u₁.1 + w₁ = u₂.1 + w₂ := sub_eq_zero.mp (hE1_inj _ hdiff_S₁ hdiff_E)
            have ⟨hu_eq, hw_eq⟩ := huw_inj u₁.1 u₁.2 w₁ hw₁ u₂.1 u₂.2 w₂ hw₂ (congr_arg (M.val *ᵥ ·) heq_sum)
            refine ⟨Subtype.ext hu_eq, ?_⟩
            ext ⟨i, hi⟩
            have h1' := hy₁ ⟨i, hi⟩
            have h2' : (M.val *ᵥ (u₂.1 + w₂)) i = glueE z wE i := congr_fun hgl i
            dsimp only [glueE] at h2'
            rw [dif_pos hi] at h2'
            rw [← h1', heq_sum, h2']
          · simp
          · simp
          · simp
      simp_rw [hJ]
      by_cases hy : (fun i => (wE i : ZMod 2)) = y
      · rw [if_pos hy]
        have hdiag : ∀ u₁ : U, ∑ u₂ : U, star (α u₁) * α u₂ *
            (if u₁ = u₂ ∧ (fun i => (wE i : ZMod 2)) = y then
              ((Real.sqrt (2 ^ E.card) : ℝ) : ℂ)⁻¹ else 0) =
            ((Complex.normSq (α u₁) : ℝ) : ℂ) * ((Real.sqrt (2 ^ E.card) : ℝ) : ℂ)⁻¹ := by
          intro u₁
          rw [Finset.sum_eq_single u₁]
          · rw [if_pos ⟨rfl, hy⟩, Complex.star_def, mul_comm (starRingEnd ℂ (α u₁)), Complex.mul_conj]
          · intro u₂ _ hu; rw [if_neg (fun h => hu h.1.symm), mul_zero]
          · intro h0; exact absurd (Finset.mem_univ u₁) h0
        simp_rw [hdiag, ← Finset.sum_mul, hα_norm, one_mul]
      · rw [if_neg hy]
        refine Finset.sum_eq_zero fun u₁ _ => Finset.sum_eq_zero fun u₂ _ => ?_
        rw [if_neg (fun h => hy h.2), mul_zero]
    rw [hdot_SE]
    simp_rw [hoverlap]
    let wE₀ : {i : Fin n // i ∈ E} → Fin 2 := fun i => y i
    rw [Finset.sum_eq_single wE₀]
    · have hwE0_eq : (fun i => (wE₀ i : ZMod 2)) = y := by ext i; rfl
      rw [if_pos hwE0_eq]
      have hsq : ((Real.sqrt (2 ^ E.card) : ℝ) : ℂ)⁻¹ * star ((Real.sqrt (2 ^ E.card) : ℝ) : ℂ)⁻¹ =
          ((2 : ℝ) ^ E.card : ℂ)⁻¹ := by
        simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv]
        congr 1; norm_cast; exact Real.mul_self_sqrt (by positivity)
      rw [hsq]; push_cast; ring
    · intro wE _ hne
      have hne' : (fun i => (wE i : ZMod 2)) ≠ y := fun h => hne (funext fun i => congr_fun h i)
      rw [if_neg hne', zero_mul]
    · intro h0; exact absurd (Finset.mem_univ wE₀) h0
  -- Sum `hrec_eval` over all `r : RecIdx` to conclude `1 - ε < expect ψ (D σ)`!
  have hsum_rec : ∑ r : RecIdx, (star ψ ⬝ᵥ ((Krec r * σ * (Krec r)ᴴ) *ᵥ ψ)).re =
      ∑ E ∈ GoodE, p ^ E.card * (1 - p) ^ (n - E.card) := by
    rw [Fintype.sum_sigma]
    have hinner : ∀ E : GoodE,
        ∑ y : ({i : Fin n // i ∈ E.1} → ZMod 2),
          (star ψ ⬝ᵥ ((Krec ⟨E, y⟩ * σ * (Krec ⟨E, y⟩)ᴴ) *ᵥ ψ)).re =
        p ^ E.1.card * (1 - p) ^ (n - E.1.card) := by
      intro E
      have hterm : ∀ y : ({i : Fin n // i ∈ E.1} → ZMod 2),
          (star ψ ⬝ᵥ ((Krec ⟨E, y⟩ * σ * (Krec ⟨E, y⟩)ᴴ) *ᵥ ψ)).re =
          p ^ E.1.card * (1 - p) ^ (n - E.1.card) / (2 : ℝ) ^ E.1.card := fun y => by
        rw [hrec_eval E y, Complex.ofReal_re]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact mul_div_cancel₀ _ (pow_ne_zero E.1.card (two_ne_zero : (2 : ℝ) ≠ 0))
    simp_rw [hinner]
    exact Finset.sum_coe_sort GoodE (fun E => p ^ E.card * (1 - p) ^ (n - E.card))
  have hpart : (∑ E ∈ GoodE, p ^ E.card * (1 - p) ^ (n - E.card)) +
      (∑ E ∈ Finset.univ.filter (fun E => ¬IsGood E), p ^ E.card * (1 - p) ^ (n - E.card)) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not Finset.univ IsGood, (finset_binomial_moments n p).1]
  have hbad' : ∑ E ∈ Finset.univ.filter (fun E => ¬IsGood E), p ^ E.card * (1 - p) ^ (n - E.card) < ε := hbad
  change 1 - ε < expect ψ (D σ)
  linarith

open Classical in
private lemma QP_erasureChannel_lower {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    max (1 - 2 * p) 0 ≤ QP (erasureChannel p) := by
  have hχ := erasureChannel_isChannel hp0 hp1
  have ⟨_, hbdd, h0mem⟩ := QPSet_nonempty_and_bddAbove hχ
  have hQP_nn : 0 ≤ QP (erasureChannel p) := le_csSup hbdd h0mem
  refine max_le ?_ hQP_nn
  by_cases hp_half : 1 / 2 ≤ p
  · linarith
  · push Not at hp_half
    by_cases hp_zero : p = 0
    · subst hp_zero; simpa using QP_erasureChannel_zero_ge
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_zero)
      -- Show `R ≤ QP (erasureChannel p)` for every `0 < R < 1 - 2 * p`
      refine le_of_forall_lt_imp_le_of_dense fun R hR => ?_
      by_cases hR0 : R ≤ 0
      · linarith
      · push Not at hR0
        let gap : ℝ := (1 - 2 * p - R) / 2
        have hgap : 0 < gap := by dsimp only [gap]; linarith
        obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / gap)
        have hN_pos : 1 ≤ N := by
          by_contra h0; have : N = 0 := by omega
          subst this; simp at hN_gt; linarith [div_pos one_pos hgap]
        have hN_r : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
        set k : ℕ := Nat.ceil (R * (N : ℝ))
        have hk_ge : R * (N : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
        have hk_lt : (k : ℝ) < R * (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
        have hk_pos : 1 ≤ k := by
          have : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk_ge
          exact_mod_cast this
        have hq_ge : R ≤ (k : ℝ) / (N : ℝ) := by rw [le_div_iff₀ hN_r]; exact hk_ge
        have hq_lt : (k : ℝ) / (N : ℝ) < 1 - 2 * p := by
          rw [div_lt_iff₀ hN_r]
          have h1 : 1 < gap * (N : ℝ) := by rwa [div_lt_iff₀ hgap, mul_comm] at hN_gt
          dsimp only [gap] at h1
          nlinarith
        -- Prove `(k : ℝ) / (N : ℝ) ∈ QPSet (erasureChannel p)`
        have hq_mem : (k : ℝ) / (N : ℝ) ∈ QPSet (erasureChannel p) := by
          intro ε hε
          let δ : ℝ := (1 - 2 * p - (k : ℝ) / (N : ℝ)) / 5
          have hδ : 0 < δ := by dsimp only [δ]; linarith
          -- Pick m : ℕ large enough so n = m * N satisfies all css_good_erasure_exists hypotheses
          obtain ⟨m, hm_gt⟩ := exists_nat_gt (max (max (4 / δ) (2 / (δ ^ 2 * ε))) (2 * (4 / ε + 3) / δ))
          have hm1 : 1 ≤ m := by
            have h1 : 4 / δ < (m : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hm_gt
            have h2 : 0 < 4 / δ := by positivity
            have : (0 : ℝ) < m := lt_trans h2 h1
            exact_mod_cast this
          set n : ℕ := m * N
          have hn1 : 1 ≤ n := Nat.mul_pos (by omega) (by omega)
          have hn_ge_m : (m : ℝ) ≤ (n : ℝ) := by
            have : m ≤ m * N := Nat.le_mul_of_pos_right m (by omega)
            exact_mod_cast this
          have hδn_ge4 : 4 < δ * (n : ℝ) := by
            have h1 : 4 / δ < (n : ℝ) := lt_of_lt_of_le
              (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hm_gt) hn_ge_m
            rwa [div_lt_iff₀ hδ, mul_comm] at h1
          have ht_pos : 1 ≤ Nat.floor (δ * (n : ℝ) / 2) := by
            rw [Nat.le_floor_iff (by positivity)]
            push_cast; linarith
          set d₂ : ℕ := Nat.floor ((p + δ) * (n : ℝ))
          set d₁ : ℕ := d₂ + m * k
          have hd2_le : (d₂ : ℝ) ≤ (p + δ) * (n : ℝ) := Nat.floor_le (by positivity)
          have hd2_lb : (p + δ) * (n : ℝ) - 1 ≤ (d₂ : ℝ) := by
            have := Nat.lt_floor_add_one ((p + δ) * (n : ℝ))
            linarith
          have hmk_eq : ((m * k : ℕ) : ℝ) = ((k : ℝ) / (N : ℝ)) * (n : ℝ) := by
            simp only [n, Nat.cast_mul]
            field_simp [ne_of_gt hN_r]
          have hd1_ub : (d₁ : ℝ) ≤ (1 - p - 3 * δ) * (n : ℝ) := by
            have : (d₁ : ℝ) = (d₂ : ℝ) + ((m * k : ℕ) : ℝ) := by simp [d₁]
            rw [this, hmk_eq]
            have hrate : (k : ℝ) / (N : ℝ) = 1 - 2 * p - 5 * δ := by simp [δ]; ring
            rw [hrate]
            nlinarith
          have hd₁ : d₁ ≤ n := by
            have : (d₁ : ℝ) ≤ (n : ℝ) := by nlinarith
            exact_mod_cast this
          have hterm1 : 1 / (δ ^ 2 * (n : ℝ)) < ε / 2 := by
            have h1 : 2 / (δ ^ 2 * ε) < (n : ℝ) := lt_of_lt_of_le
              (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hm_gt) hn_ge_m
            have hden : 0 < δ ^ 2 * (n : ℝ) := by positivity
            rw [div_lt_iff₀ hden]
            rw [div_lt_iff₀ (by positivity)] at h1
            nlinarith
          have hterm2 : 2 / ((2 : ℝ) ^ (Nat.floor (δ * (n : ℝ) / 2) - 1)) < ε / 2 := by
            set t : ℕ := Nat.floor (δ * (n : ℝ) / 2) - 1
            have ht_lb : 4 / ε < (t : ℝ) := by
              have h1 : 2 * (4 / ε + 3) / δ < (n : ℝ) :=
                lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hm_gt) hn_ge_m
              rw [div_lt_iff₀ hδ] at h1
              have hfl : δ * (n : ℝ) / 2 - 1 < (Nat.floor (δ * (n : ℝ) / 2) : ℝ) := by
                linarith [Nat.lt_floor_add_one (δ * (n : ℝ) / 2)]
              have ht_cast : (t : ℝ) = (Nat.floor (δ * (n : ℝ) / 2) : ℝ) - 1 := by
                simp only [t, Nat.cast_sub ht_pos, Nat.cast_one]
              linarith
            have hpow_ge : (t : ℝ) < (2 : ℝ) ^ t := by
              have hnat : t < 2 ^ t := Nat.lt_two_pow_self
              exact_mod_cast hnat
            have h4 : 4 / ε < (2 : ℝ) ^ t := lt_trans ht_lb hpow_ge
            rw [div_lt_iff₀ (by positivity)]
            rw [div_lt_iff₀ hε] at h4
            linarith
          obtain ⟨M, hM⟩ := css_good_erasure_exists (ε := ε) hn1 (Nat.le_add_right d₂ (m * k)) hd₁
            hp0 hp1 hδ hd2_lb hd1_ub (by linarith) ht_pos
          have hM' : ∑ E ∈ Finset.univ.filter (fun E : Finset (Fin n) =>
              ¬((∀ x : Fin n → ZMod 2, (∀ i : Fin n, d₁ ≤ i.val → x i = 0) →
                  (∀ i : Fin n, i ∉ E → (M.val *ᵥ x) i = 0) → x = 0) ∧
                (∀ z : Fin n → ZMod 2, (∀ w : Fin n → ZMod 2, (∀ i : Fin n, d₂ ≤ i.val → w i = 0) →
                  z ⬝ᵥ (M.val *ᵥ w) = 0) → (∀ i : Fin n, i ∉ E → z i = 0) → z = 0))),
              p ^ E.card * (1 - p) ^ (n - E.card) < ε := by
            convert hM using 2
            ext E; simp only [d₁, Finset.mem_filter, Finset.mem_univ, true_and]
          obtain ⟨V, D, hV_dim, hD, hfid⟩ := css_erasure_recovery (Nat.le_add_right d₂ (m * k)) hd₁
            hp0 hp1 M hM'
          refine ⟨n, hn1, V, D, by rw [hV_dim]; positivity, hD, ?_, hfid⟩
          rw [hV_dim, Nat.add_sub_cancel_left, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
            Real.logb_self_eq_one one_lt_two, mul_one, hmk_eq]
          field_simp [ne_of_gt (Nat.cast_pos.mpr hn1 : (0 : ℝ) < n)]
        exact le_trans hq_ge (le_csSup hbdd hq_mem)

end Eq61Proof

/-- Main result, Eq. (61) (pp. 5, 15): for every `p ∈ [0, 1]`, the erasure channel
`χ_p : L(ℂ²) → L(ℂ³)` has `Q_E(χ_p) = Q_P(χ_p) = max{1 − 2p, 0}`; the sets defining `Q_E(χ_p)`
(Definition 1) and `Q_P(χ_p)` (protected-subspace capacity, declared reading) are nonempty and
bounded above. -/
theorem solution (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (QESet (erasureChannel p)).Nonempty ∧ BddAbove (QESet (erasureChannel p)) ∧
      QE (erasureChannel p) = max (1 - 2 * p) 0 ∧
      (QPSet (erasureChannel p)).Nonempty ∧ BddAbove (QPSet (erasureChannel p)) ∧
      QP (erasureChannel p) = max (1 - 2 * p) 0 := by
  have hχ := Eq61Proof.erasureChannel_isChannel hp0 hp1
  have ⟨hQE_ne, hQE_bdd, _⟩ := QCapNoEncoding.eq_5 (erasureChannel p) hχ
  have ⟨hQP_ne, hQP_bdd, _⟩ := Eq61Proof.QPSet_nonempty_and_bddAbove hχ
  have hQP_le_QE : QP (erasureChannel p) ≤ QE (erasureChannel p) :=
    csSup_le_csSup hQE_bdd hQP_ne (QCapNoEncoding.QPSet_subset_QESet (erasureChannel p) hχ)
  have hQE_le : QE (erasureChannel p) ≤ max (1 - 2 * p) 0 :=
    Eq61Proof.QE_erasureChannel_upper hp0 hp1
  have hQP_ge : max (1 - 2 * p) 0 ≤ QP (erasureChannel p) :=
    Eq61Proof.QP_erasureChannel_lower hp0 hp1
  exact ⟨hQE_ne, hQE_bdd, le_antisymm hQE_le (le_trans hQP_ge hQP_le_QE),
    hQP_ne, hQP_bdd, le_antisymm (le_trans hQP_le_QE hQE_le) hQP_ge⟩
