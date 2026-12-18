-- Prove2me | solution 1 for OptLindbladSim.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:59:46.592936+00:00
-- url     : https://prove2.me/submissions/f2cbf4bb-daa0-4efe-8fb2-62e15f055fb1

import Definitions.hex_c0.hex_6c.Def_OptLindbladSim_Reuse
import Definitions.hex_16.hex_a4.Def_OptLindbladSim_Polynomials

set_option autoImplicit false
set_option synthInstance.maxSize 4096
open scoped Matrix ComplexConjugate ComplexOrder

open OptLindbladSim
open LindbladQueryOptimal.Simulation

set_option linter.unusedSectionVars false

namespace Lemma51Aux

variable {P K ι : Type} [Fintype P] [Fintype K] [Fintype ι] [DecidableEq P]
    [DecidableEq K] [DecidableEq ι]

/-- Action of the call `S^{(ℓ₀)}` on a public row `(a, x)`. -/
lemma scall_inl {N : ℕ} (S : Op (P ⊕ K)) (ℓ0 : Fin N) (M : Matrix ((Fin N × P) ⊕ K) ι ℂ)
    (a : Fin N) (x : P) (y : ι) :
    (Scall S ℓ0 * M) (Sum.inl (a, x)) y =
      if a = ℓ0 then
        (∑ y', S (Sum.inl x) (Sum.inl y') * M (Sum.inl (ℓ0, y')) y +
          ∑ k, S (Sum.inl x) (Sum.inr k) * M (Sum.inr k) y)
      else M (Sum.inl (a, x)) y := by
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Scall,
    Matrix.of_apply]
  by_cases ha : a = ℓ0
  · subst ha
    simp only [true_and, ne_eq, not_true_eq_false, false_and, and_false, if_false, if_true,
      ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  · simp only [ha, false_and, if_false, ne_eq, not_false_eq_true, true_and, zero_mul,
      Finset.sum_const_zero, add_zero, ite_mul, one_mul]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp

/-- Action of the call `S^{(ℓ₀)}` on a private row `k`. -/
lemma scall_inr {N : ℕ} (S : Op (P ⊕ K)) (ℓ0 : Fin N) (M : Matrix ((Fin N × P) ⊕ K) ι ℂ)
    (k : K) (y : ι) :
    (Scall S ℓ0 * M) (Sum.inr k) y =
      ∑ y', S (Sum.inr k) (Sum.inl y') * M (Sum.inl (ℓ0, y')) y +
        ∑ k', S (Sum.inr k) (Sum.inr k') * M (Sum.inr k') y := by
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Scall,
    Matrix.of_apply, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- The expected state after the first `n` calls, all public copies started at `c • e0`. -/
def Tst (N : ℕ) (S : Op (P ⊕ K)) (e0 : Matrix P ι ℂ) (Γ : Matrix K ι ℂ) (W : Matrix P ι ℂ)
    (c : ℂ) (n : ℕ) : Matrix ((Fin N × P) ⊕ K) ι ℂ := fun o y =>
  match o with
  | .inl (ℓ, x) =>
      c * (if ℓ.val < n then W x y - (blk01 S * (blk11 S ^ ℓ.val * Γ)) x y else e0 x y)
  | .inr k => c * (Γ k y - (blk11 S ^ n * Γ) k y)

lemma blk01_mul_apply (S : Op (P ⊕ K)) (M : Matrix K ι ℂ) (x : P) (y : ι) :
    (blk01 S * M) x y = ∑ k, S (Sum.inl x) (Sum.inr k) * M k y := by
  simp [Matrix.mul_apply, blk01, Matrix.toBlocks₁₂]

lemma blk11_mul_apply (S : Op (P ⊕ K)) (M : Matrix K ι ℂ) (k : K) (y : ι) :
    (blk11 S * M) k y = ∑ k', S (Sum.inr k) (Sum.inr k') * M k' y := by
  simp [Matrix.mul_apply, blk11, Matrix.toBlocks₂₂]

lemma tst_step {N : ℕ} (S : Op (P ⊕ K)) (e0 : Matrix P ι ℂ) (Γ : Matrix K ι ℂ)
    (W : Matrix P ι ℂ)
    (hW : ∀ x y, ∑ y', S (Sum.inl x) (Sum.inl y') * e0 y' y +
      ∑ k, S (Sum.inl x) (Sum.inr k) * Γ k y = W x y)
    (hG : ∀ k y, ∑ y', S (Sum.inr k) (Sum.inl y') * e0 y' y +
      ∑ k', S (Sum.inr k) (Sum.inr k') * Γ k' y = Γ k y)
    (c : ℂ) (n : ℕ) (h : n < N) :
    Scall S (⟨n, h⟩ : Fin N) * Tst N S e0 Γ W c n = Tst N S e0 Γ W c (n + 1) := by
  funext o y
  rcases o with ⟨a, x⟩ | k
  · rw [scall_inl]
    by_cases ha : a = ⟨n, h⟩
    · subst ha
      simp only [if_true, Tst, lt_irrefl, if_false, Nat.lt_succ_self]
      have e1 : ∑ y', S (Sum.inl x) (Sum.inl y') * (c * e0 y' y) =
          c * ∑ y', S (Sum.inl x) (Sum.inl y') * e0 y' y := by
        rw [Finset.mul_sum]; congr 1; funext y'; ring
      have e2 : ∑ k, S (Sum.inl x) (Sum.inr k) * (c * (Γ k y - (blk11 S ^ n * Γ) k y)) =
          c * (∑ k, S (Sum.inl x) (Sum.inr k) * Γ k y -
            (blk01 S * (blk11 S ^ n * Γ)) x y) := by
        rw [blk01_mul_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; funext k; ring
      rw [e1, e2, ← hW x y]
      ring
    · have hval : a.val ≠ n := fun hv => ha (Fin.ext hv)
      rw [if_neg ha]
      simp only [Tst]
      have : (a.val < n) ↔ (a.val < n + 1) := by omega
      by_cases h1 : a.val < n
      · rw [if_pos h1, if_pos (this.mp h1)]
      · rw [if_neg h1, if_neg (fun h2 => h1 (this.mpr h2))]
  · rw [scall_inr]
    simp only [Tst, lt_irrefl, if_false]
    have e1 : ∑ y', S (Sum.inr k) (Sum.inl y') * (c * e0 y' y) =
        c * ∑ y', S (Sum.inr k) (Sum.inl y') * e0 y' y := by
      rw [Finset.mul_sum]; congr 1; funext y'; ring
    have e2 : ∑ k', S (Sum.inr k) (Sum.inr k') * (c * (Γ k' y - (blk11 S ^ n * Γ) k' y)) =
        c * (∑ k', S (Sum.inr k) (Sum.inr k') * Γ k' y -
          (blk11 S ^ (n + 1) * Γ) k y) := by
      rw [pow_succ', Matrix.mul_assoc, blk11_mul_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; funext k'; ring
    rw [e1, e2, ← hG k y]
    ring

lemma star_ite_zero (p : Prop) [Decidable p] (a : ℂ) :
    star (if p then a else 0) = if p then star a else 0 := by
  split_ifs <;> simp

lemma take_succ_prod {N : ℕ} (S : Op (P ⊕ K)) (n : ℕ) (h : n < N) :
    (((List.finRange N).take (n + 1)).map (Scall S)).reverse.prod =
      Scall S (⟨n, h⟩ : Fin N) * (((List.finRange N).take n).map (Scall S)).reverse.prod := by
  rw [List.take_succ_eq_append_getElem (by simpa using h)]
  simp [List.getElem_finRange]

lemma invariant {N : ℕ} (S : Op (P ⊕ K)) (e0 : Matrix P ι ℂ) (Γ : Matrix K ι ℂ)
    (W : Matrix P ι ℂ)
    (hW : ∀ x y, ∑ y', S (Sum.inl x) (Sum.inl y') * e0 y' y +
      ∑ k, S (Sum.inl x) (Sum.inr k) * Γ k y = W x y)
    (hG : ∀ k y, ∑ y', S (Sum.inr k) (Sum.inl y') * e0 y' y +
      ∑ k', S (Sum.inr k) (Sum.inr k') * Γ k' y = Γ k y)
    (c : ℂ) (X0 : Matrix ((Fin N × P) ⊕ K) ι ℂ) (hX0 : X0 = Tst N S e0 Γ W c 0) :
    ∀ n, n ≤ N →
      (((List.finRange N).take n).map (Scall S)).reverse.prod * X0 = Tst N S e0 Γ W c n := by
  intro n
  induction n with
  | zero => intro _; simp [hX0]
  | succ n ih =>
    intro hn
    rw [take_succ_prod S n (by omega), Matrix.mul_assoc, ih (by omega), tst_step S e0 Γ W hW hG]

lemma fhat_jin_inl {N : ℕ} (F : Op (Fin N)) (e0 : Matrix P ι ℂ) (hN : 0 < N) (ℓ : Fin N)
    (x : P) (y : ι) :
    (Fhat (P := P) (K := K) F * jin (N := N) (K := K) e0) (Sum.inl (ℓ, x)) y = F ℓ ⟨0, hN⟩ * e0 x y := by
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Fhat,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.kronecker_apply, jin,
    Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Matrix.one_apply]
  rw [Finset.sum_eq_single (⟨0, hN⟩ : Fin N)]
  · simp
  · intro b _ hb
    have : b.val ≠ 0 := fun h => hb (Fin.ext h)
    simp [this]
  · simp

lemma fhat_jin_inr {N : ℕ} (F : Op (Fin N)) (e0 : Matrix P ι ℂ) (k : K) (y : ι) :
    (Fhat (P := P) (K := K) F * jin (N := N) (K := K) e0) (Sum.inr k) y = 0 := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fhat, jin, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂]

lemma fhat_jout_inl {N : ℕ} (F : Op (Fin N)) (hN : 0 < N) (ℓ : Fin N) (x' x : P) :
    (Fhat (P := P) (K := K) F * jout (N := N) (P := P) (K := K)) (Sum.inl (ℓ, x')) x =
      F ℓ ⟨0, hN⟩ * (if x' = x then 1 else 0) := by
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Fhat,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.kronecker_apply, jout,
    Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Matrix.one_apply]
  rw [Finset.sum_eq_single (⟨0, hN⟩ : Fin N)]
  · by_cases hx : x' = x
    · subst hx; simp
    · simp [hx]
  · intro b _ hb
    have : b.val ≠ 0 := fun h => hb (Fin.ext h)
    simp [this]
  · simp

lemma fhat_jout_inr {N : ℕ} (F : Op (Fin N)) (k : K) (x : P) :
    (Fhat (P := P) (K := K) F * jout (N := N) (P := P) (K := K)) (Sum.inr k) x = 0 := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fhat, jout, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂]

end Lemma51Aux

open Lemma51Aux in
/-- Lemma 5.1 (Approximation error of `P_N`), arXiv:2609.18757v2, p. 24, for every operator `S` on
a public space `P` and a private space `K` with a catalyst `Γ` satisfying (62),
`S(ψ_0 ⊕ Γψ) = Wψ ⊕ Γψ`: for every `N ≥ 1` and every unitary `F_N` with
`F_N|0⟩ = N^{−1/2} Σ_ℓ |ℓ⟩`, the reuse map `P_N` of (68) satisfies `W − P_N = S_01 g_N(S_11) Γ` (71). -/
theorem solution {P K ι : Type} [Fintype P] [Fintype K] [Fintype ι] [DecidableEq P]
    [DecidableEq K] [DecidableEq ι] (S : Op (P ⊕ K)) (e0 : Matrix P ι ℂ) (Γ : Matrix K ι ℂ)
    (W : Matrix P ι ℂ) (hS : S * Matrix.fromRows e0 Γ = Matrix.fromRows W Γ) (N : ℕ) (hN : 1 ≤ N)
    (F : Op (Fin N)) (hF : IsUniformPrep F) :
    W - reuseP S e0 F = blk01 S * (Polynomial.aeval (blk11 S) (gPoly N) * Γ) := by
  have hN0 : 0 < N := hN
  set c : ℂ := ((Real.sqrt N : ℝ) : ℂ)⁻¹ with hc
  have hFc : ∀ ℓ : Fin N, F ℓ ⟨0, hN0⟩ = c := fun ℓ => hF.2 ℓ hN0
  have hW : ∀ x y, ∑ y', S (Sum.inl x) (Sum.inl y') * e0 y' y +
      ∑ k, S (Sum.inl x) (Sum.inr k) * Γ k y = W x y := by
    intro x y
    have h := congrFun (congrFun hS (Sum.inl x)) y
    simpa [Matrix.mul_apply, Fintype.sum_sum_type] using h
  have hG : ∀ k y, ∑ y', S (Sum.inr k) (Sum.inl y') * e0 y' y +
      ∑ k', S (Sum.inr k) (Sum.inr k') * Γ k' y = Γ k y := by
    intro k y
    have h := congrFun (congrFun hS (Sum.inr k)) y
    simpa [Matrix.mul_apply, Fintype.sum_sum_type] using h
  have hX0 : Fhat (P := P) (K := K) F * jin (N := N) (K := K) e0 = Tst N S e0 Γ W c 0 := by
    funext o y
    rcases o with ⟨ℓ, x⟩ | k
    · rw [fhat_jin_inl F e0 hN0, hFc]; simp [Tst]
    · rw [fhat_jin_inr]; simp [Tst]
  have hT : ((List.finRange N).map (Scall S)).reverse.prod *
      (Fhat (P := P) (K := K) F * jin (N := N) (K := K) e0) = Tst N S e0 Γ W c N := by
    have h := invariant S e0 Γ W hW hG c _ hX0 N le_rfl
    rwa [List.take_of_length_le (by simp)] at h
  have hP : reuseP S e0 F = (Fhat (P := P) (K := K) F * jout (N := N) (P := P) (K := K))ᴴ *
      Tst N S e0 Γ W c N := by
    unfold reuseP reuseU
    simp only [Matrix.mul_assoc]
    rw [hT, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hcc : star c * c = ((N : ℝ) : ℂ)⁻¹ := by
    rw [hc, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg N)]
  have hg : Polynomial.aeval (blk11 S) (gPoly N) =
      ((N : ℝ)⁻¹ : ℝ) • ∑ k ∈ Finset.range N, blk11 S ^ k := by
    rw [gPoly, map_mul, Polynomial.aeval_C, map_sum, ← Algebra.smul_def]
    simp only [Polynomial.aeval_X_pow]
  rw [hP, hg, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum]
  ext x y
  rw [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Matrix.smul_apply, Matrix.sum_apply]
  simp only [Matrix.conjTranspose_apply, fhat_jout_inl F hN0, fhat_jout_inr, hFc, star_zero,
    zero_mul, Finset.sum_const_zero, add_zero, mul_ite, mul_one, mul_zero, star_ite_zero, ite_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Tst, Fin.is_lt, if_true]
  rw [Complex.real_smul, ← Fin.sum_univ_eq_sum_range (fun k => (blk01 S * (blk11 S ^ k * Γ)) x y)]
  have hN' : ((N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  calc W x y - ∑ ℓ : Fin N, star c * (c * (W x y - (blk01 S * (blk11 S ^ ℓ.val * Γ)) x y))
      = W x y - (star c * c) * ∑ ℓ : Fin N, (W x y - (blk01 S * (blk11 S ^ ℓ.val * Γ)) x y) := by
        rw [Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro ℓ _; ring
    _ = (((N : ℝ)⁻¹ : ℝ) : ℂ) * ∑ ℓ : Fin N, (blk01 S * (blk11 S ^ ℓ.val * Γ)) x y := by
        rw [hcc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        field_simp
        ring
