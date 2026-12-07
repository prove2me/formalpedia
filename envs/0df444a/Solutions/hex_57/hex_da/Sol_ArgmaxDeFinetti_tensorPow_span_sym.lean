-- Prove2me | solution 1 for ArgmaxDeFinetti.tensorPow_span_sym
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T09:58:27.159692+00:00
-- url     : https://prove2.me/submissions/13f64a4e-987e-4dfa-be16-c27b337db351

import Mathlib
import Definitions.hex_68.hex_fd.Def_ArgmaxDeFinetti_IsSym

set_option autoImplicit false

open Matrix

namespace ArgmaxDeFinetti

open MvPolynomial

lemma permOp_mulVec {n d : ℕ} (π : Equiv.Perm (Fin n)) (ψ : Vec n d) (x : Fin n → Fin d) :
    (OptimalSpectrum.Entangled.permOp (ι := Fin d) π *ᵥ ψ) x = ψ (x ∘ π) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (x ∘ π)]
  · have : (x ∘ π) ∘ π.symm = x := by funext k; simp
    simp [OptimalSpectrum.Entangled.permOp, this]
  · intro y _ hy
    simp only [OptimalSpectrum.Entangled.permOp, of_apply]
    rw [if_neg, zero_mul]
    rintro rfl
    apply hy
    funext k
    simp
  · simp

lemma isSym_iff {n d : ℕ} (ψ : Vec n d) :
    IsSym ψ ↔ ∀ (π : Equiv.Perm (Fin n)) (x : Fin n → Fin d), ψ (x ∘ π) = ψ x := by
  unfold IsSym
  constructor
  · intro h π x
    rw [← permOp_mulVec π ψ x, h π]
  · intro h π
    funext x
    rw [permOp_mulVec, h]

/-- The symmetric tensors, as a submodule. -/
def symSub (n d : ℕ) : Submodule ℂ (Vec n d) where
  carrier := {ψ | ∀ (π : Equiv.Perm (Fin n)) (x : Fin n → Fin d), ψ (x ∘ π) = ψ x}
  add_mem' := by
    intro a b ha hb π x
    simp only [Pi.add_apply, ha π x, hb π x]
  zero_mem' := by intro π x; rfl
  smul_mem' := by
    intro c a ha π x
    simp only [Pi.smul_apply, ha π x]

lemma tensorPow_mem {n d : ℕ} (u : Fin d → ℂ) : tensorPow u n ∈ symSub n d := by
  intro π x
  exact Equiv.prod_comp π (fun k => u (x k))

lemma card_comp_perm {n d : ℕ} (x : Fin n → Fin d) (σ : Equiv.Perm (Fin n)) (a : Fin d) :
    (Finset.univ.filter fun j => (x ∘ σ) j ≤ a).card =
      (Finset.univ.filter fun j => x j ≤ a).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp σ (fun j => if x j ≤ a then 1 else 0)

lemma exists_perm_of_card {n d : ℕ} (x y : Fin n → Fin d)
    (h : ∀ a, (Finset.univ.filter fun j => x j ≤ a).card =
      (Finset.univ.filter fun j => y j ≤ a).card) :
    ∃ π : Equiv.Perm (Fin n), x ∘ π = y := by
  have hx := Tuple.monotone_sort x
  have hy := Tuple.monotone_sort y
  have hc : ∀ a, (Finset.univ.filter fun j => (x ∘ Tuple.sort x) j ≤ a).card =
      (Finset.univ.filter fun j => (y ∘ Tuple.sort y) j ≤ a).card := fun a => by
    rw [card_comp_perm, card_comp_perm, h]
  have heq : x ∘ Tuple.sort x = y ∘ Tuple.sort y := by
    funext i
    apply le_antisymm
    · have h1 := (Tuple.lt_card_le_iff_apply_le_of_monotone (j := i)
        (a := (y ∘ Tuple.sort y) i) hy).2 le_rfl
      rw [← hc] at h1
      exact (Tuple.lt_card_le_iff_apply_le_of_monotone hx).1 h1
    · have h1 := (Tuple.lt_card_le_iff_apply_le_of_monotone (j := i)
        (a := (x ∘ Tuple.sort x) i) hx).2 le_rfl
      rw [hc] at h1
      exact (Tuple.lt_card_le_iff_apply_le_of_monotone hy).1 h1
  refine ⟨Tuple.sort x * (Tuple.sort y)⁻¹, ?_⟩
  funext k
  have := congrFun heq ((Tuple.sort y)⁻¹ k)
  simpa [Equiv.Perm.mul_apply] using this

/-- The exponent vector of the monomial `∏ₖ X_{x k}`. -/
noncomputable def cnt {n d : ℕ} (x : Fin n → Fin d) : Fin d →₀ ℕ := ∑ k, Finsupp.single (x k) 1

lemma card_le_eq {n d : ℕ} (x : Fin n → Fin d) (a : Fin d) :
    (Finset.univ.filter fun j => x j ≤ a).card =
      ∑ b, if b ≤ a then cnt x b else 0 := by
  simp only [cnt, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.card_filter]
  have : ∀ b : Fin d, (if b ≤ a then ∑ k, (if x k = b then 1 else 0) else 0) =
      ∑ k, (if x k = b then (if b ≤ a then 1 else 0) else 0) := by
    intro b
    split_ifs with hb
    · exact Finset.sum_congr rfl fun k _ => by split_ifs <;> rfl
    · exact (Finset.sum_eq_zero fun k _ => by split_ifs <;> rfl).symm
  rw [Finset.sum_congr rfl fun b _ => this b, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_ite_eq]
  simp

lemma exists_perm_of_cnt {n d : ℕ} (x y : Fin n → Fin d) (h : cnt x = cnt y) :
    ∃ π : Equiv.Perm (Fin n), x ∘ π = y :=
  exists_perm_of_card x y fun a => by rw [card_le_eq, card_le_eq, h]

lemma prod_X_eq_monomial {n d : ℕ} (x : Fin n → Fin d) :
    (∏ k, X (x k) : MvPolynomial (Fin d) ℂ) = monomial (cnt x) 1 := by
  rw [cnt, monomial_sum_one]
  rfl

theorem span_iff {n d : ℕ} (ψ : Vec n d) :
    ψ ∈ Submodule.span ℂ (Set.range (fun u : Fin d → ℂ => tensorPow u n)) ↔ IsSym ψ := by
  classical
  rw [isSym_iff]
  constructor
  · intro hψ
    have hle : Submodule.span ℂ (Set.range (fun u : Fin d → ℂ => tensorPow u n)) ≤ symSub n d :=
      Submodule.span_le.2 (by rintro _ ⟨u, rfl⟩; exact tensorPow_mem u)
    exact hle hψ
  · intro hsym
    by_contra hnot
    obtain ⟨f, hfψ, hfW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    have hf0 : ∀ u : Fin d → ℂ, f (tensorPow u n) = 0 := by
      intro u
      have : f (tensorPow u n) ∈ (Submodule.span ℂ
          (Set.range (fun u : Fin d → ℂ => tensorPow u n))).map f :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨u, rfl⟩)
      rw [hfW] at this
      exact (Submodule.mem_bot ℂ).1 this
    let c : (Fin n → Fin d) → ℂ := fun x => f (fun j => if x = j then 1 else 0)
    have hfv : ∀ v : Vec n d, f v = ∑ x, v x * c x := by
      intro v
      conv_lhs => rw [pi_eq_sum_univ v]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, c]
    let Q : MvPolynomial (Fin d) ℂ := ∑ x, C (c x) * ∏ k, X (x k)
    have hQ : Q = 0 := by
      apply MvPolynomial.funext
      intro u
      have := hf0 u
      rw [hfv] at this
      simp only [Q, map_sum, map_mul, eval_C, map_prod, eval_X, map_zero]
      rw [← this]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [tensorPow]
      ring
    have hcoef : ∀ m : Fin d →₀ ℕ,
        ∑ x ∈ Finset.univ.filter (fun x => cnt x = m), c x = 0 := by
      intro m
      have := congrArg (coeff m) hQ
      simp only [Q, coeff_sum, prod_X_eq_monomial, coeff_C_mul, coeff_monomial, coeff_zero,
        mul_ite, mul_one, mul_zero] at this
      rw [Finset.sum_filter]
      exact this
    apply hfψ
    rw [hfv]
    rw [← Finset.sum_fiberwise_of_maps_to (g := cnt) (t := Finset.univ.image cnt)
      (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x))]
    refine Finset.sum_eq_zero fun m hm => ?_
    obtain ⟨x0, -, hx0⟩ := Finset.mem_image.1 hm
    have hconst : ∀ x ∈ Finset.univ.filter (fun x => cnt x = m), ψ x * c x = ψ x0 * c x := by
      intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨π, hπ⟩ := exists_perm_of_cnt x0 x (hx0.trans hx.2.symm)
      rw [← hπ, hsym]
    rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum, hcoef m, mul_zero]

end ArgmaxDeFinetti

open ArgmaxDeFinetti in
theorem solution (n d : ℕ) (ψ : Vec n d) :
    ψ ∈ Submodule.span ℂ (Set.range (fun u : Fin d → ℂ => tensorPow u n)) ↔ IsSym ψ :=
  span_iff ψ

#print axioms solution
