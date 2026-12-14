-- Prove2me | solution 1 for SemisimpleQFT.theorem_2_11
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:01:25.997483+00:00
-- url     : https://prove2.me/submissions/add4cc2a-9683-4f47-bcf7-333f09ea3d61

import Definitions.hex_f3.hex_f6.Def_SemisimpleQFT_Fourier

open scoped BigOperators ComplexConjugate

open SemisimpleQFT

namespace P2M_579b0ac1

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

lemma dim_ne_zero (F : FourierData A Λ J) (m : J) : (F.dim (F.lab m) : ℂ) ≠ 0 := by
  rw [Nat.cast_ne_zero]
  have : Nonempty {i : J // F.lab i = F.lab m} := ⟨⟨m, rfl⟩⟩
  exact (Nat.card_pos (α := {i : J // F.lab i = F.lab m})).ne'

lemma regTrace_mul_E (F : FourierData A Λ J) {i j : J} (h : F.lab i = F.lab j) (y : A) :
    regTrace A (y * F.E i j) = (F.dim (F.lab i) : ℂ) * F.rep y j i := by
  rw [regTrace_eq F, map_mul, F.rep_E h, Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same, mul_one, h]
  · intro m _ hmj
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hmj, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

noncomputable def regTraceLin (A : Type*) [Ring A] [Algebra ℂ A] : A →ₗ[ℂ] ℂ :=
  (LinearMap.trace ℂ A).comp (LinearMap.mul ℂ A)

lemma regTraceLin_apply (z : A) : regTraceLin A z = regTrace A z := rfl

lemma sepLeft (F : FourierData A Λ J) (x : A) (hx : ∀ y : A, regTrace A (x * y) = 0) : x = 0 := by
  apply F.rep_injective
  rw [map_zero]
  ext k l
  by_cases h : F.lab k = F.lab l
  · have := hx (F.E l k)
    rw [regTrace_mul_E F h.symm] at this
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 (dim_ne_zero F l)
    · simpa using h0
  · simpa using F.rep_block x k l h

lemma repr_eq_of_isRegDual {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ A)
    (bs : ι → A) (hbs : IsRegDual b bs) (x : A) (a : ι) :
    b.repr x a = regTrace A (bs a * x) := by
  have hbs' : ∀ i j, regTrace A (bs i * b j) = if i = j then 1 else 0 := hbs
  conv_rhs => rw [← b.sum_repr x]
  rw [← regTraceLin_apply, Finset.mul_sum, map_sum]
  simp_rw [mul_smul_comm, map_smul, regTraceLin_apply, hbs']
  simp

lemma exists_dual {ι : Type*} [Fintype ι] [DecidableEq ι] (F : FourierData A Λ J)
    (b : Module.Basis ι ℂ A) : ∃ bs : ι → A, IsRegDual b bs := by
  have : FiniteDimensional ℂ A := Module.Finite.of_basis b
  let B : A →ₗ[ℂ] Module.Dual ℂ A := (LinearMap.mul ℂ A).compr₂ (regTraceLin A)
  have hB : ∀ x y, B x y = regTrace A (x * y) := fun x y => rfl
  have hinj : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply sepLeft F x
    intro y
    rw [← hB, hx]
    rfl
  have hsurj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hinj
  choose bs hbs using fun a => hsurj (b.coord a)
  refine ⟨bs, fun a c => ?_⟩
  rw [← hB, hbs a, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simp only [eq_comm]

lemma formula {ι : Type*} [Fintype ι] [DecidableEq ι] (F : FourierData A Λ J)
    (b : Module.Basis ι ℂ A) (bs : ι → A) (hbs : IsRegDual b bs) (i j : J)
    (hij : F.lab i = F.lab j) :
    F.E i j = (F.dim (F.lab i) : ℂ) • ∑ a : ι, F.rep (bs a) j i • b a := by
  conv_lhs => rw [← b.sum_repr (F.E i j)]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [repr_eq_of_isRegDual b bs hbs, regTrace_mul_E F hij, smul_smul]

end P2M_579b0ac1

theorem solution {A : Type*} [Ring A] [Algebra ℂ A] {Λ J ι : Type*}
    [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    (F : FourierData A Λ J) (b : Module.Basis ι ℂ A) :
    (∃ bs : ι → A, IsRegDual b bs) ∧
    ∀ bs : ι → A, IsRegDual b bs → ∀ i j : J, F.lab i = F.lab j →
      F.E i j = (F.dim (F.lab i) : ℂ) • ∑ a : ι, F.rep (bs a) j i • b a :=
  ⟨P2M_579b0ac1.exists_dual F b, fun bs hbs i j hij => P2M_579b0ac1.formula F b bs hbs i j hij⟩

