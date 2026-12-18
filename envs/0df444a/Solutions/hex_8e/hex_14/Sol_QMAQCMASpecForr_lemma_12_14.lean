-- Prove2me | solution 1 for QMAQCMASpecForr.lemma_12_14
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:09:53.71249+00:00
-- url     : https://prove2.me/submissions/5c350148-611a-4988-af15-cd8d7afe73fa

import Mathlib
import Definitions.hex_ba.hex_53.Def_QMAQCMASpecForr_Purify

set_option autoImplicit false
set_option linter.unusedSectionVars false

open QMAQCMASpecForr
open scoped BigOperators ComplexOrder
open Matrix Classical

namespace Lemma1214Proof

section Euclid

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A vector as an element of the Euclidean space `ℓ²(ι)`. -/
noncomputable def E (ψ : ι → ℂ) : EuclideanSpace ℂ ι := WithLp.toLp 2 ψ

lemma E_sub (ψ φ : ι → ℂ) : E (ψ - φ) = E ψ - E φ := rfl

lemma E_add (ψ φ : ι → ℂ) : E (ψ + φ) = E ψ + E φ := rfl

lemma E_sum {κ : Type} (s : Finset κ) (f : κ → ι → ℂ) : E (∑ k ∈ s, f k) = ∑ k ∈ s, E (f k) := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, E_add, ih]

lemma norm_E_sq (ψ : ι → ℂ) : ‖E ψ‖ ^ 2 = ∑ r, ‖ψ r‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

lemma vnorm_eq (ψ : ι → ℂ) : vnorm ψ = ‖E ψ‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

lemma sum_normsq_eq_re (z : ι → ℂ) : ∑ r, ‖z r‖ ^ 2 = (star z ⬝ᵥ z).re := by
  simp only [dotProduct, Pi.star_apply]
  rw [Complex.re_sum]
  congr 1
  funext r
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

lemma eq_of_sq_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]

lemma le_of_sq_le {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]

/-- Unitary matrices preserve the Euclidean norm. -/
lemma norm_unitary (V : Matrix ι ι ℂ) (hV : V ∈ Matrix.unitaryGroup ι ℂ) (ψ : ι → ℂ) :
    ‖E (V *ᵥ ψ)‖ = ‖E ψ‖ := by
  apply eq_of_sq_eq (norm_nonneg _) (norm_nonneg _)
  rw [norm_E_sq, norm_E_sq, sum_normsq_eq_re, sum_normsq_eq_re, Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have hu : Vᴴ * V = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hV
    rwa [Matrix.star_eq_conjTranspose] at this
  rw [hu, Matrix.one_mulVec]

/-- A product of contractions is a contraction. -/
lemma norm_list_prod_le (L : List (Matrix ι ι ℂ))
    (hL : ∀ M ∈ L, ∀ v : ι → ℂ, ‖E (M *ᵥ v)‖ ≤ ‖E v‖) (v : ι → ℂ) :
    ‖E (L.prod *ᵥ v)‖ ≤ ‖E v‖ := by
  induction L generalizing v with
  | nil => simp
  | cons M L ih =>
    rw [List.prod_cons, ← Matrix.mulVec_mulVec]
    exact (hL M List.mem_cons_self _).trans
      (ih (fun M' hM' => hL M' (List.mem_cons_of_mem _ hM')) v)

end Euclid

section Prod

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The tensor product `a ⊗ b` of two vectors. -/
def prodVec (a : ι → ℂ) (b : κ → ℂ) : ι × κ → ℂ := fun p => a p.1 * b p.2

lemma kron_mulVec_prodVec (M : Matrix ι ι ℂ) (N : Matrix κ κ ℂ) (a : ι → ℂ) (b : κ → ℂ) :
    Matrix.kroneckerMap (· * ·) M N *ᵥ prodVec a b = prodVec (M *ᵥ a) (N *ᵥ b) := by
  funext p
  simp only [Matrix.mulVec, dotProduct, prodVec, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma norm_prodVec (a : ι → ℂ) (b : κ → ℂ) : ‖E (prodVec a b)‖ = ‖E a‖ * ‖E b‖ := by
  apply eq_of_sq_eq (norm_nonneg _) (by positivity)
  rw [mul_pow, norm_E_sq, norm_E_sq, norm_E_sq, Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [prodVec, norm_mul, mul_pow]

lemma prodVec_sub_right (a : ι → ℂ) (b b' : κ → ℂ) :
    prodVec a b - prodVec a b' = prodVec a (b - b') := by
  funext p
  simp only [prodVec, Pi.sub_apply]
  ring

end Prod

variable {n : ℕ}

/-- Bit flip at `y`. -/
def flipAt (y : Cube n) (u : UT n) : UT n := Function.update u y (!(u y))

lemma flipAt_flipAt (y : Cube n) (u : UT n) : flipAt y (flipAt y u) = u := by
  unfold flipAt
  funext z
  by_cases hz : z = y
  · subst hz
    simp
  · simp [Function.update_of_ne hz]

lemma Xt_mulVec (y : Cube n) (u : UT n → ℂ) : Xt y *ᵥ u = fun u₀ => u (flipAt y u₀) := by
  funext u₀
  simp only [Matrix.mulVec, dotProduct, Xt]
  rw [Finset.sum_eq_single (flipAt y u₀)]
  · have : u₀ = Function.update (flipAt y u₀) y (!(flipAt y u₀ y)) := by
      have := (flipAt_flipAt y u₀).symm
      exact this
    rw [if_pos this, one_mul]
  · intro u' _ hne
    rw [if_neg, zero_mul]
    intro h
    apply hne
    have h2 : flipAt y u₀ = flipAt y (flipAt y u') := by
      rw [h]
      rfl
    rw [h2, flipAt_flipAt]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma norm_Xt (y : Cube n) (u : UT n → ℂ) : ‖E (Xt y *ᵥ u)‖ = ‖E u‖ := by
  apply eq_of_sq_eq (norm_nonneg _) (norm_nonneg _)
  rw [norm_E_sq, norm_E_sq, Xt_mulVec]
  let e : UT n ≃ UT n :=
    { toFun := flipAt y, invFun := flipAt y, left_inv := flipAt_flipAt y,
      right_inv := flipAt_flipAt y }
  exact Equiv.sum_comp e (fun v => ‖u v‖ ^ 2)

lemma norm_Zt (y : Cube n) (u : UT n → ℂ) : ‖E (Zt y *ᵥ u)‖ = ‖E u‖ := by
  apply eq_of_sq_eq (norm_nonneg _) (norm_nonneg _)
  rw [norm_E_sq, norm_E_sq]
  congr 1
  funext v
  simp only [Zt, Matrix.mulVec_diagonal]
  split_ifs <;> simp

lemma norm_Kxyb_le {T : ℕ} (y : Fin T → Cube n) (b : Fin T → Bool) (x : Fin (bcount b) → Bool)
    (u : UT n → ℂ) : ‖E (Kxyb y b x *ᵥ u)‖ ≤ ‖E u‖ := by
  unfold Kxyb
  apply norm_list_prod_le
  intro M hM v
  simp only [List.mem_map, List.mem_reverse] at hM
  obtain ⟨i, -, rfl⟩ := hM
  unfold Kop
  split_ifs
  · exact (norm_Xt _ v).le
  · exact (norm_Zt _ v).le

lemma norm_Ayb_le {T : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : Matrix (Reg n W) (Reg n W) ℂ) (hA : A ∈ Matrix.unitaryGroup (Reg n W) ℂ)
    (y : Fin T → Cube n) (b : Fin T → Bool) (v : Reg n W → ℂ) :
    ‖E (Ayb A y b *ᵥ v)‖ ≤ ‖E v‖ := by
  unfold Ayb
  apply norm_list_prod_le
  intro M hM w
  simp only [List.mem_map, List.mem_reverse] at hM
  obtain ⟨i, -, rfl⟩ := hM
  rw [← Matrix.mulVec_mulVec, norm_unitary _ hA]
  apply le_of_sq_le (norm_nonneg _) (norm_nonneg _)
  rw [norm_E_sq, norm_E_sq]
  apply Finset.sum_le_sum
  intro r _
  simp only [projBY, Matrix.mulVec_diagonal]
  split_ifs
  · simp
  · rw [zero_mul, norm_zero, zero_pow two_ne_zero]
    positivity

end Lemma1214Proof

open Lemma1214Proof

theorem solution :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (ℓ T : ℕ), 1 ≤ ℓ →
      ∀ (W : Type) [Fintype W] [DecidableEq W] [Inhabited W]
        (A : Matrix (Reg n W) (Reg n W) ℂ), A ∈ Matrix.unitaryGroup (Reg n W) ℂ →
        ∀ (B B' : SFamily n ℓ T) (m : ℝ),
          (∀ y b x, vnorm ((B y b x - B' y b x) *ᵥ initS n ℓ) ≤ m) →
          vnorm (psiB A B - psiB A B') ≤ (2 : ℝ) ^ (2 * n * T) * m := by
  refine ⟨2, ?_⟩
  intro n hn ℓ T _ W _ _ _ A hA B B' m hm
  -- the initial vector is a product vector
  set e0 : Reg n W → ℂ := fun r => if r = (false, zeroC n, default) then 1 else 0 with he0
  set eb : UT n → ℂ := fun u => if u = (fun _ => false) then 1 else 0 with heb
  have hinit : (initFull : Full n ℓ W → ℂ) = prodVec e0 (prodVec eb (initS n ℓ)) := by
    funext p
    obtain ⟨r, u, f⟩ := p
    simp only [initFull, prodVec, he0, heb]
    by_cases h1 : r = (false, zeroC n, default) <;> by_cases h2 : u = (fun _ => false) <;>
      simp [h1, h2]
  have hlift : liftA (ℓ := ℓ) A *ᵥ initFull = prodVec (A *ᵥ e0) (prodVec eb (initS n ℓ)) := by
    rw [hinit, liftA, kron_mulVec_prodVec, Matrix.one_mulVec]
  have he0n : ‖E e0‖ = 1 := by
    apply eq_of_sq_eq (norm_nonneg _) zero_le_one
    rw [norm_E_sq, one_pow, Finset.sum_eq_single (false, zeroC n, default)]
    · simp [he0]
    · intro r _ hr
      simp [he0, hr]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hebn : ‖E eb‖ = 1 := by
    apply eq_of_sq_eq (norm_nonneg _) zero_le_one
    rw [norm_E_sq, one_pow, Finset.sum_eq_single (fun _ => false)]
    · simp [heb]
    · intro r _ hr
      simp [heb, hr]
    · intro h
      exact absurd (Finset.mem_univ _) h
  -- the difference of the two states, term by term
  have hdiff : psiB A B - psiB A B' = ∑ y : Fin T → Cube n, ∑ b : Fin T → Bool,
      ∑ x : Fin (bcount b) → Bool, prodVec (Ayb A y b *ᵥ (A *ᵥ e0))
        (prodVec (Kxyb y b x *ᵥ eb) ((B y b x - B' y b x) *ᵥ initS n ℓ)) := by
    unfold psiB
    rw [hlift, Matrix.sum_mulVec, Matrix.sum_mulVec, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    rw [Matrix.sum_mulVec, Matrix.sum_mulVec, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    rw [Matrix.sum_mulVec, Matrix.sum_mulVec, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [kron_mulVec_prodVec, kron_mulVec_prodVec, kron_mulVec_prodVec, kron_mulVec_prodVec,
      prodVec_sub_right, prodVec_sub_right, Matrix.sub_mulVec]
  -- each term has norm at most `m`
  have hterm : ∀ (y : Fin T → Cube n) (b : Fin T → Bool) (x : Fin (bcount b) → Bool),
      ‖E (prodVec (Ayb A y b *ᵥ (A *ᵥ e0))
        (prodVec (Kxyb y b x *ᵥ eb) ((B y b x - B' y b x) *ᵥ initS n ℓ)))‖ ≤ m := by
    intro y b x
    rw [norm_prodVec, norm_prodVec]
    have h1 : ‖E (Ayb A y b *ᵥ (A *ᵥ e0))‖ ≤ 1 := by
      have := norm_Ayb_le A hA y b (A *ᵥ e0)
      rw [norm_unitary _ hA, he0n] at this
      exact this
    have h2 : ‖E (Kxyb y b x *ᵥ eb)‖ ≤ 1 := by
      have := norm_Kxyb_le y b x eb
      rw [hebn] at this
      exact this
    have h3 : ‖E ((B y b x - B' y b x) *ᵥ initS n ℓ)‖ ≤ m := by
      rw [← vnorm_eq]
      exact hm y b x
    have n1 := norm_nonneg (E (Ayb A y b *ᵥ (A *ᵥ e0)))
    have n2 := norm_nonneg (E (Kxyb y b x *ᵥ eb))
    have n3 := norm_nonneg (E ((B y b x - B' y b x) *ᵥ initS n ℓ))
    calc ‖E (Ayb A y b *ᵥ (A *ᵥ e0))‖ * (‖E (Kxyb y b x *ᵥ eb)‖ *
          ‖E ((B y b x - B' y b x) *ᵥ initS n ℓ)‖)
        ≤ 1 * (1 * ‖E ((B y b x - B' y b x) *ᵥ initS n ℓ)‖) := by
          apply mul_le_mul h1 _ (by positivity) zero_le_one
          exact mul_le_mul h2 le_rfl n3 zero_le_one
      _ ≤ m := by linarith
  have hm0 : 0 ≤ m := by
    have := hm (fun _ => zeroC n) (fun _ => false) (fun _ => false)
    exact le_trans (by rw [vnorm_eq]; exact norm_nonneg _) this
  -- triangle inequality and counting
  rw [vnorm_eq, hdiff, E_sum]
  calc ‖∑ y : Fin T → Cube n, E (∑ b : Fin T → Bool, ∑ x : Fin (bcount b) → Bool,
        prodVec (Ayb A y b *ᵥ (A *ᵥ e0))
          (prodVec (Kxyb y b x *ᵥ eb) ((B y b x - B' y b x) *ᵥ initS n ℓ)))‖
      ≤ ∑ y : Fin T → Cube n, ∑ b : Fin T → Bool, ∑ x : Fin (bcount b) → Bool, m := by
        refine (norm_sum_le _ _).trans ?_
        apply Finset.sum_le_sum
        intro y _
        rw [E_sum]
        refine (norm_sum_le _ _).trans ?_
        apply Finset.sum_le_sum
        intro b _
        rw [E_sum]
        refine (norm_sum_le _ _).trans ?_
        apply Finset.sum_le_sum
        intro x _
        exact hterm y b x
    _ ≤ ∑ _y : Fin T → Cube n, ∑ _b : Fin T → Bool, (2 : ℝ) ^ T * m := by
        apply Finset.sum_le_sum
        intro y _
        apply Finset.sum_le_sum
        intro b _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ hm0
        have hb : bcount b ≤ T := by
          unfold bcount
          exact (Finset.card_le_univ _).trans (by simp)
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hb
    _ = (2 : ℝ) ^ (n * T + T + T) * m := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
          Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        push_cast
        rw [pow_add, pow_add, pow_mul]
        ring
    _ ≤ (2 : ℝ) ^ (2 * n * T) * m := by
        apply mul_le_mul_of_nonneg_right _ hm0
        apply pow_le_pow_right₀ (by norm_num)
        nlinarith
