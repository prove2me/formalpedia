-- Prove2me | solution 1 for SemisimpleQFT.lemma_2_13
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:03:31.674544+00:00
-- url     : https://prove2.me/submissions/3351a162-226d-406b-b2d3-b57bfd6fe751

import Definitions.hex_f3.hex_f6.Def_SemisimpleQFT_Fourier

open scoped BigOperators ComplexConjugate

open SemisimpleQFT

namespace P2M_4b630ea7

variable {A : Type*} [Ring A] [Algebra ℂ A] {Λ J : Type*} [Fintype J] [DecidableEq J]

open scoped Classical in
lemma sum_Idx {M : Type*} [AddCommMonoid M] (F : FourierData A Λ J) (g : J → J → M) :
    ∑ p : F.Idx, g p.row p.col = ∑ i, ∑ j, if F.lab i = F.lab j then g i j else 0 := by
  rw [← Fintype.sum_prod_type' (fun i j => if F.lab i = F.lab j then g i j else 0)]
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) (fun q : J × J => g q.1 q.2)).symm

lemma rep_EI (F : FourierData A Λ J) (p : F.Idx) :
    F.rep (F.EI p) = Matrix.single p.row p.col (1 : ℂ) :=
  F.rep_E (i := p.row) (j := p.col) p.2

/-- coordinates in the Fourier basis -/
noncomputable def coordEquiv (F : FourierData A Λ J) : A ≃ₗ[ℂ] (F.Idx → ℂ) where
  toFun x := fun p => F.rep x p.row p.col
  map_add' x y := by ext p; simp
  map_smul' c x := by ext p; simp
  invFun c := ∑ p, c p • F.EI p
  left_inv x := by
    classical
    apply F.rep_injective
    simp only [map_sum, map_smul, rep_EI]
    rw [sum_Idx F (fun i j => F.rep x i j • Matrix.single i j (1 : ℂ))]
    conv_rhs => rw [Matrix.matrix_eq_sum_single (F.rep x)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [Matrix.smul_single, smul_eq_mul, mul_one]
    · rw [F.rep_block x i j h, Matrix.single_zero]
  right_inv c := by
    funext p
    simp only [map_sum, map_smul, rep_EI, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      rw [Matrix.single_apply_of_ne, mul_zero]
      rintro ⟨h1, h2⟩
      exact hqp (Subtype.ext (Prod.ext h1 h2))
    · intro h; exact absurd (Finset.mem_univ p) h

noncomputable def fbasis (F : FourierData A Λ J) : Module.Basis F.Idx ℂ A :=
  Module.Basis.ofEquivFun (coordEquiv F)

lemma fbasis_repr (F : FourierData A Λ J) (x : A) (p : F.Idx) :
    (fbasis F).repr x p = F.rep x p.row p.col := rfl

lemma fbasis_apply (F : FourierData A Λ J) (p : F.Idx) : fbasis F p = F.EI p := by
  rw [fbasis, Module.Basis.coe_ofEquivFun]
  simp [coordEquiv, Pi.single_apply]

lemma regTrace_eq_Idx (F : FourierData A Λ J) (z : A) :
    regTrace A z = ∑ p : F.Idx, F.rep z p.row p.row := by
  unfold regTrace
  rw [LinearMap.trace_eq_matrix_trace ℂ (fbasis F)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, fbasis_repr,
    LinearMap.mulLeft_apply, map_mul, fbasis_apply, rep_EI]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_single_apply_same, mul_one]

lemma regTrace_eq (F : FourierData A Λ J) (z : A) :
    regTrace A z = ∑ m : J, (F.dim (F.lab m) : ℂ) * F.rep z m m := by
  classical
  rw [regTrace_eq_Idx F z, sum_Idx F (fun i _ => F.rep z i i)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1
  rw [FourierData.dim, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2
  ext j
  simp [eq_comm]

lemma regTrace_mul_E (F : FourierData A Λ J) {i j : J} (h : F.lab i = F.lab j) (y : A) :
    regTrace A (y * F.E i j) = (F.dim (F.lab i) : ℂ) * F.rep y j i := by
  rw [regTrace_eq F, map_mul, F.rep_E h, Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same, mul_one, h]
  · intro m _ hmj
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hmj, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

end P2M_4b630ea7

theorem solution {A : Type*} [Ring A] [Algebra ℂ A] {Λ J : Type*}
    [Fintype J] [DecidableEq J] (F : FourierData A Λ J) :
    (∀ i j k l : J, F.lab i = F.lab j → F.lab k = F.lab l →
      F.E i j * F.E k l = if j = k then F.E i l else 0) ∧
    (∀ i j k l : J, F.lab i = F.lab j → F.lab k = F.lab l →
      regTrace A (F.E i j * F.E k l) = if k = j ∧ l = i then (F.dim (F.lab i) : ℂ) else 0) ∧
    (∀ (a : A) (i j : J), F.lab i = F.lab j →
      a * F.E i j = ∑ k : J, F.rep a k i • F.E k j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j k l hij hkl
    apply F.rep_injective
    rw [map_mul, F.rep_E hij, F.rep_E hkl]
    split_ifs with hjk
    · subst hjk
      rw [F.rep_E (hij.trans hkl), Matrix.single_mul_single_same, mul_one]
    · rw [map_zero, Matrix.single_mul_single_of_ne _ _ _ _ hjk]
  · intro i j k l hij hkl
    rw [P2M_4b630ea7.regTrace_mul_E F hkl, F.rep_E hij]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      rw [Matrix.single_apply_same, mul_one, hkl]
    · rw [Matrix.single_apply_of_ne, mul_zero]
      rintro ⟨h1, h2⟩
      exact h ⟨h2.symm, h1.symm⟩
  · intro a i j hij
    apply F.rep_injective
    rw [map_mul, F.rep_E hij, map_sum]
    have key : ∀ k, F.rep (F.rep a k i • F.E k j) = F.rep a k i • Matrix.single k j (1 : ℂ) := by
      intro k
      rw [map_smul]
      by_cases hk : F.lab k = F.lab j
      · rw [F.rep_E hk]
      · rw [F.rep_block a k i (fun h => hk (h.trans hij)), zero_smul, zero_smul]
    simp only [key]
    ext m n
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, Matrix.mul_apply,
      smul_eq_mul]
    by_cases hjn : j = n <;> simp [hjn]
