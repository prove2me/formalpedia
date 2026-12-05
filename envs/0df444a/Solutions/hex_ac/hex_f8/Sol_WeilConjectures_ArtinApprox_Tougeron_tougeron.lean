-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.Tougeron.tougeron
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:21.940328+00:00
-- url     : https://prove2.me/submissions/943dbcc2-ac06-4dd4-a4af-5e9f795bc5fa

import Mathlib
import Definitions.hex_d4.hex_4e.Def_WeilConjectures_ArtinApprox_Tougeron
import Theorems.hex_33.hex_34.Thm_WeilConjectures_ArtinApprox_Tougeron_exists_eval_eq_zero_of_isUnit_det

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.Tougeron.tougeron`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.ArtinApprox.Tougeron

open MvPolynomial IsLocalRing

universe u

/-- Tougeron's implicit function theorem in a henselian local ring -/
theorem _root_.solution {R : Type u} [CommRing R] [HenselianLocalRing R] {σ : Type*} [Fintype σ]
    [DecidableEq σ] {h : ℕ} (f : Fin h → MvPolynomial σ R) (col : Fin h → σ) (𝔞 : Ideal R)
    (h𝔞 : 𝔞 ≤ maximalIdeal R) (y₀ : σ → R)
    (hf : ∀ i, eval y₀ (f i) ∈ Ideal.span
      {(Matrix.of fun i k ↦ eval y₀ (pderiv (col k) (f i))).det ^ 2} * 𝔞) :
    ∃ y : σ → R, (∀ i, eval y (f i) = 0) ∧
      (∀ j, y j - y₀ j ∈ Ideal.span {(Matrix.of fun i k ↦ eval y₀ (pderiv (col k) (f i))).det} * 𝔞) ∧
      ∀ j, j ∉ Set.range col → y j = y₀ j := by
  set M : Matrix (Fin h) (Fin h) R := Matrix.of fun i k ↦ eval y₀ (pderiv (col k) (f i)) with hM
  set δ := M.det with hδ
  choose a ha hfa using fun i ↦ Ideal.mem_span_singleton_mul.mp (hf i)
  let z : Fin h → MvPolynomial (Fin h) R := fun l ↦ ∑ k, C (M.adjugate l k) * X k
  let W : σ → MvPolynomial (Fin h) R := fun j ↦ ∑ l, if col l = j then z l else 0
  let α : MvPolynomial σ R →ₐ[R] MvPolynomial (Fin h) R := aeval fun j ↦ C (y₀ j) + C δ * W j
  let β : MvPolynomial σ R →ₐ[R] MvPolynomial (Fin h) R :=
    (Algebra.ofId R (MvPolynomial (Fin h) R)).comp (aeval y₀)
  let Q : Ideal (MvPolynomial (Fin h) R) := Ideal.span (Set.range X)
  have hβ : ∀ p, β p = C (eval y₀ p) := fun p ↦ by
    simp [β, Algebra.ofId_apply, MvPolynomial.algebraMap_eq]
  have hd : ∀ j, α (X j) - β (X j) = C δ * W j := fun j ↦ by
    rw [hβ]; simp [α]
  have hXQ : ∀ k, (X k : MvPolynomial (Fin h) R) ∈ Q := fun k ↦ Ideal.subset_span ⟨k, rfl⟩
  have hzQ : ∀ l, z l ∈ Q := fun l ↦ Q.sum_mem fun k _ ↦ Q.mul_mem_left _ (hXQ k)
  have hWQ : ∀ j, W j ∈ Q := fun j ↦ Q.sum_mem fun l _ ↦ by
    split_ifs
    · exact hzQ l
    · exact Q.zero_mem
  have hdI : ∀ j, α (X j) - β (X j) ∈ Ideal.span {C δ} * Q := fun j ↦ by
    rw [hd]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (hWQ j)
  have hsum : ∀ i, ∑ j, β (pderiv j (f i)) * (α (X j) - β (X j)) = C (δ ^ 2) * X i := by
    intro i
    simp only [hd]
    simp only [hβ]
    have e : ∀ j, C (eval y₀ (pderiv j (f i))) * (C δ * W j) =
        C δ * ∑ l, if col l = j then C (M i l) * z l else 0 := fun j ↦ by
      simp only [W, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs with hl
      · subst hl; simp only [hM, Matrix.of_apply]; ring
      · ring
    simp only [e, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [sum_C_mul_adjugate, ← hδ, map_pow]; ring
  have hrem : ∀ i, ∃ q ∈ Q ^ 2, α (f i) = C (δ ^ 2) * (C (a i) + X i + q) := by
    intro i
    have ht := taylor_sub_mem_sq α β _ hdI (f i)
    rw [mul_pow, Ideal.span_singleton_pow, hsum i] at ht
    obtain ⟨q, hq, hqe⟩ := Ideal.mem_span_singleton_mul.mp ht
    refine ⟨q, hq, ?_⟩
    rw [hβ, ← hfa i] at hqe
    rw [map_pow] at hqe ⊢
    simp only [map_mul, map_pow] at hqe ⊢
    linear_combination -hqe
  choose q hq hαq using hrem
  set g : Fin h → MvPolynomial (Fin h) R := fun i ↦ C (a i) + X i + q i with hg
  have hQker : ∀ {p}, p ∈ Q → eval (0 : Fin h → R) p = 0 := by
    intro p hp
    have : Q ≤ RingHom.ker (eval (0 : Fin h → R)) := by
      rw [Ideal.span_le]; rintro _ ⟨k, rfl⟩; simp
    exact this hp
  have hq0 : ∀ i, eval (0 : Fin h → R) (q i) = 0 := fun i ↦
    hQker (Ideal.pow_le_self two_ne_zero (hq i))
  have hg0 : ∀ i, eval (0 : Fin h → R) (g i) ∈ maximalIdeal R := fun i ↦ by
    have e : eval (0 : Fin h → R) (g i) = a i := by
      simp only [hg, map_add, eval_C, eval_X, Pi.zero_apply, hq0, add_zero]
    rw [e]; exact h𝔞 (ha i)
  have hJ : (Matrix.of fun a b : Fin h ↦ eval (0 : Fin h → R) (pderiv b (g a))) = 1 := by
    ext i b
    simp only [Matrix.of_apply, hg, map_add, pderiv_C, pderiv_X, hQker (pderiv_mem_of_mem_sq Q b (hq i)),
      add_zero, zero_add, Matrix.one_apply, Pi.single_apply]
    split_ifs <;> simp
  obtain ⟨u, hu, hum⟩ := exists_eval_eq_zero_of_isUnit_det g 0 hg0 (by rw [hJ, Matrix.det_one]; exact isUnit_one)

  set L : Ideal R := Ideal.span (Set.range u) with hL
  have hQL : Q.map (eval u) = L := by
    rw [Ideal.map_span, ← Set.range_comp]
    congr 1
    ext; simp
  have hqL : ∀ i, eval u (q i) ∈ L * L := fun i ↦ by
    rw [← pow_two, ← hQL, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (hq i)
  have hLm : L ≤ maximalIdeal R := by
    rw [hL, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    simpa using hum k
  have hL𝔞 : L ≤ 𝔞 := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal R)
      (Submodule.fg_span (Set.finite_range u))
      (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge ?_
    rw [hL, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have e : u i = -a i + -eval u (q i) := by
      have := hu i
      simp only [hg, map_add, eval_C, eval_X] at this
      linear_combination this
    rw [e]
    refine Submodule.add_mem_sup (𝔞.neg_mem (ha i)) ?_
    rw [Ideal.smul_eq_mul]
    exact (Ideal.mul_mono_left hLm) ((L * L).neg_mem (hqL i))

  let Θ : MvPolynomial (Fin h) R →ₐ[R] R := aeval u
  have hΘ : ∀ p, Θ p = eval u p := fun p ↦ by simp [Θ]
  have hΘL : ∀ {p}, p ∈ Q → Θ p ∈ 𝔞 := fun hp ↦ by
    rw [hΘ]; exact hL𝔞 (hQL ▸ Ideal.mem_map_of_mem _ hp)
  refine ⟨fun j ↦ y₀ j + δ * Θ (W j), fun i ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_⟩
  · have e : aeval (fun j ↦ y₀ j + δ * Θ (W j)) = Θ.comp α :=
      MvPolynomial.algHom_ext fun j ↦ by simp [α, Θ]
    rw [← coe_aeval_eq_eval, e]
    change Θ (α (f i)) = 0
    rw [hαq i, map_mul]
    change _ * Θ (g i) = 0
    rw [hΘ (g i), hu i, mul_zero]
  · rw [add_sub_cancel_left]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (hΘL (hWQ j))
  · have hW0 : W j = 0 := Finset.sum_eq_zero fun l _ ↦ if_neg fun hl ↦ hj ⟨l, hl⟩
    simp [hW0]

end WeilConjectures.ArtinApprox.Tougeron
end

end
