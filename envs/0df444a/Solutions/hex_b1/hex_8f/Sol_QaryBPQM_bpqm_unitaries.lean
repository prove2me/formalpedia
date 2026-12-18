-- Prove2me | solution 1 for QaryBPQM.bpqm_unitaries
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:02:37.365507+00:00
-- url     : https://prove2.me/submissions/3cef00b9-5ce3-4f8a-90fd-ba344f3c9bc0

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_cd.hex_bf.Def_QaryBPQM_Unitaries

open QaryBPQM
open Finset
open scoped Kronecker Matrix InnerProductSpace ComplexConjugate

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BU


lemma rou_eq (q : ℕ) (k : ZMod q) :
    rou q k = Complex.exp (2 * Real.pi * Complex.I / q) ^ k.val := by
  rw [rou, ← Complex.exp_nat_mul]
  congr 1
  ring

lemma prim (q : ℕ) [NeZero q] : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / q)) q :=
  Complex.isPrimitiveRoot_exp q (NeZero.ne q)

lemma rou_add (q : ℕ) [NeZero q] (a b : ZMod q) : rou q (a + b) = rou q a * rou q b := by
  rw [rou_eq, rou_eq, rou_eq, ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ (prim q).pow_eq_one).symm

lemma rou_zero (q : ℕ) [NeZero q] : rou q 0 = 1 := by
  rw [rou_eq, ZMod.val_zero, pow_zero]

lemma rou_ne_one (q : ℕ) [NeZero q] (c : ZMod q) (hc : c ≠ 0) : rou q c ≠ 1 := by
  rw [rou_eq]
  intro h
  have hdvd := (prim q).pow_eq_one_iff_dvd c.val |>.mp h
  have hlt := ZMod.val_lt c
  have hpos : 0 < c.val := by
    rcases Nat.eq_zero_or_pos c.val with h0 | h0
    · exact absurd ((ZMod.val_eq_zero c).mp h0) hc
    · exact h0
  exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)

/-- the additive character `j ↦ ω^{c j}` -/
noncomputable def qbChar (q : ℕ) [NeZero q] (c : ZMod q) : AddChar (ZMod q) ℂ where
  toFun j := rou q (c * j)
  map_zero_eq_one' := by simp [rou_zero]
  map_add_eq_mul' a b := by rw [mul_add, rou_add]

lemma sum_rou (q : ℕ) [NeZero q] (c : ZMod q) :
    ∑ j : ZMod q, rou q (c * j) = if c = 0 then (q : ℂ) else 0 := by
  split_ifs with hc
  · subst hc; simp [rou_zero]
  · have hne : qbChar q c ≠ 1 := by
      intro h
      have := congrArg (fun χ : AddChar (ZMod q) ℂ => χ 1) h
      simp only [qbChar, AddChar.coe_mk, mul_one, AddChar.one_apply] at this
      exact rou_ne_one q c hc this
    have := AddChar.sum_eq_zero_of_ne_one hne
    simpa [qbChar] using this

lemma inner_tensor {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (a a' : EuclideanSpace ℂ ι₁)
    (b b' : EuclideanSpace ℂ ι₂) :
    ⟪tensorVec a b, tensorVec a' b'⟫_ℂ = ⟪a, a'⟫_ℂ * ⟪b, b'⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
  simp only [tensorVec, PiLp.toLp_apply, RCLike.inner_apply, map_mul]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  ring

lemma rou_conj (q : ℕ) [NeZero q] (a : ZMod q) : conj (rou q a) = rou q (-a) := by
  have h1 : rou q a * rou q (-a) = 1 := by rw [← rou_add, add_neg_cancel, rou_zero]
  have hn : ‖rou q a‖ = 1 := by
    rw [rou, show 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ)
      = ((2 * Real.pi * a.val / q : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have h2 : rou q a * conj (rou q a) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
  have hne : rou q a ≠ 0 := by intro h; rw [h] at hn; simp at hn
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

lemma sqrt_q_sq (q : ℕ) : ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = q := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp

lemma fourier_inner (q : ℕ) [NeZero q] (j j' : ZMod q) :
    ⟪fourierVec q j, fourierVec q j'⟫_ℂ = if j = j' then 1 else 0 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [PiLp.inner_apply]
  simp only [fourierVec, fourierFn, PiLp.toLp_apply, RCLike.inner_apply]
  have h1 : ∀ i : ZMod q, rou q (i * j') / ((Real.sqrt q : ℝ) : ℂ) *
      conj (rou q (i * j) / ((Real.sqrt q : ℝ) : ℂ)) = (1 / (q : ℂ)) * rou q ((j' - j) * i) := by
    intro i
    rw [map_div₀, Complex.conj_ofReal, rou_conj, div_mul_div_comm, ← rou_add, sqrt_q_sq]
    rw [show i * j' + -(i * j) = (j' - j) * i by ring]
    ring
  simp_rw [h1]
  rw [← Finset.mul_sum, sum_rou]
  by_cases h : j = j'
  · subst h; simp [hq0]
  · rw [if_neg (sub_ne_zero.mpr (Ne.symm h)), if_neg h, mul_zero]


section general

variable {ι ι' : Type} [Fintype ι] [Fintype ι']

lemma matApply_ketbra (a : EuclideanSpace ℂ ι) (b v : EuclideanSpace ℂ ι') :
    matApply (ketbra a b) v = ⟪b, v⟫_ℂ • a := by
  ext i
  simp only [matApply, ketbra, Matrix.mulVec, dotProduct, PiLp.toLp_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

lemma matApply_add (U V : Matrix ι ι' ℂ) (v : EuclideanSpace ℂ ι') :
    matApply (U + V) v = matApply U v + matApply V v := by
  ext i
  simp [matApply, Matrix.add_mulVec]

lemma matApply_smul (c : ℂ) (U : Matrix ι ι' ℂ) (v : EuclideanSpace ℂ ι') :
    matApply (c • U) v = c • matApply U v := by
  ext i
  simp [matApply, Matrix.smul_mulVec]

lemma matApply_sum {K : Type} [Fintype K] (U : K → Matrix ι ι' ℂ) (v : EuclideanSpace ℂ ι') :
    matApply (∑ k, U k) v = ∑ k, matApply (U k) v := by
  ext i
  simp [matApply, Matrix.sum_mulVec]

lemma matApply_vadd (U : Matrix ι ι' ℂ) (v w : EuclideanSpace ℂ ι') :
    matApply U (v + w) = matApply U v + matApply U w := by
  ext i
  simp [matApply, Matrix.mulVec_add]

lemma matApply_vsmul (U : Matrix ι ι' ℂ) (c : ℂ) (v : EuclideanSpace ℂ ι') :
    matApply U (c • v) = c • matApply U v := by
  ext i
  simp [matApply, Matrix.mulVec_smul]

lemma matApply_vsum {K : Type} [Fintype K] (U : Matrix ι ι' ℂ) (c : K → ℂ)
    (v : K → EuclideanSpace ℂ ι') :
    matApply U (∑ k, c k • v k) = ∑ k, c k • matApply U (v k) := by
  ext i
  simp [matApply, Matrix.mulVec_sum, Matrix.mulVec_smul]

lemma matApply_mul {ι'' : Type} [Fintype ι''] (U : Matrix ι ι' ℂ) (V : Matrix ι' ι'' ℂ)
    (v : EuclideanSpace ℂ ι'') : matApply (U * V) v = matApply U (matApply V v) := by
  ext i
  simp [matApply, Matrix.mulVec_mulVec]

lemma ketbra_mul_ketbra {ι'' : Type} [Fintype ι''] (a : EuclideanSpace ℂ ι)
    (b c : EuclideanSpace ℂ ι') (d : EuclideanSpace ℂ ι'') :
    ketbra a b * ketbra c d = ⟪b, c⟫_ℂ • ketbra a d := by
  ext i j
  simp only [ketbra, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

lemma ketbra_conjTranspose (a : EuclideanSpace ℂ ι) (b : EuclideanSpace ℂ ι') :
    (ketbra a b)ᴴ = ketbra b a := by
  ext i j
  simp [ketbra, Matrix.conjTranspose_apply, mul_comm]

/-- Completeness of an orthonormal basis. -/
lemma complete {K : Type} [Fintype K] [DecidableEq K] (f : K → EuclideanSpace ℂ K)
    (hf : ∀ k k', ⟪f k, f k'⟫_ℂ = if k = k' then 1 else 0) :
    ∑ k, ketbra (f k) (f k) = 1 := by
  set M : Matrix K K ℂ := Matrix.of fun i k => f k i with hM
  have h1 : Mᴴ * M = 1 := by
    ext k k'
    rw [Matrix.mul_apply, Matrix.one_apply, ← hf k k', PiLp.inner_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [hM, RCLike.inner_apply, mul_comm]
  have h2 : M * Mᴴ = 1 := mul_eq_one_comm.mp h1
  rw [← h2]
  ext i j
  simp [hM, Matrix.mul_apply, Matrix.sum_apply, ketbra]

/-- A matrix sending one orthonormal basis to another is unitary. -/
lemma unitary_onb {K : Type} [Fintype K] [DecidableEq K] (e f : K → EuclideanSpace ℂ K)
    (he : ∀ k k', ⟪e k, e k'⟫_ℂ = if k = k' then 1 else 0)
    (hf : ∀ k k', ⟪f k, f k'⟫_ℂ = if k = k' then 1 else 0) :
    (∑ k, ketbra (f k) (e k)) ∈ Matrix.unitaryGroup K ℂ ∧
      ∀ k, matApply (∑ k', ketbra (f k') (e k')) (e k) = f k := by
  constructor
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_sum]
    simp_rw [ketbra_conjTranspose]
    rw [Finset.sum_mul_sum]
    simp_rw [ketbra_mul_ketbra, he]
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact complete f hf
  · intro k
    rw [matApply_sum]
    simp_rw [matApply_ketbra, he]
    simp

end general

section fourier

variable {q : ℕ} [NeZero q]

lemma tensor_fourier_inner (a b c d : ZMod q) :
    ⟪tensorVec (fourierVec q a) (fourierVec q b), tensorVec (fourierVec q c) (fourierVec q d)⟫_ℂ =
      if (a, b) = (c, d) then 1 else 0 := by
  rw [inner_tensor, fourier_inner, fourier_inner]
  by_cases h1 : a = c <;> by_cases h2 : b = d <;> simp [h1, h2]

/-- The product Fourier basis. -/
noncomputable def eB (q : ℕ) [NeZero q] (p : ZMod q × ZMod q) : EuclideanSpace ℂ (ZMod q × ZMod q) :=
  tensorVec (fourierVec q p.1) (fourierVec q p.2)

/-- The image basis of `Ũ^⊞`. -/
noncomputable def fC (q : ℕ) [NeZero q] (p : ZMod q × ZMod q) : EuclideanSpace ℂ (ZMod q × ZMod q) :=
  tensorVec (fourierVec q (p.1 + p.2)) (fourierVec q (-p.2))

/-- The image basis of `U₊`. -/
noncomputable def fP (q : ℕ) [NeZero q] (p : ZMod q × ZMod q) : EuclideanSpace ℂ (ZMod q × ZMod q) :=
  tensorVec (fourierVec q (p.1 + p.2)) (fourierVec q p.2)

lemma eB_on (k k' : ZMod q × ZMod q) : ⟪eB q k, eB q k'⟫_ℂ = if k = k' then 1 else 0 := by
  rw [eB, eB, tensor_fourier_inner]

lemma fC_on (k k' : ZMod q × ZMod q) : ⟪fC q k, fC q k'⟫_ℂ = if k = k' then 1 else 0 := by
  rw [fC, fC, tensor_fourier_inner]
  congr 1
  apply propext
  constructor
  · intro h
    simp only [Prod.mk.injEq] at h
    have h2 : k.2 = k'.2 := neg_inj.mp h.2
    have h1 : k.1 = k'.1 := by
      have := h.1
      rw [h2] at this
      exact add_right_cancel this
    exact Prod.ext h1 h2
  · intro h
    rw [h]

lemma fP_on (k k' : ZMod q × ZMod q) : ⟪fP q k, fP q k'⟫_ℂ = if k = k' then 1 else 0 := by
  rw [fP, fP, tensor_fourier_inner]
  congr 1
  apply propext
  constructor
  · intro h
    simp only [Prod.mk.injEq] at h
    have h2 : k.2 = k'.2 := h.2
    have h1 : k.1 = k'.1 := by
      have := h.1
      rw [h2] at this
      exact add_right_cancel this
    exact Prod.ext h1 h2
  · intro h
    rw [h]

lemma UcheckTilde_eq : UcheckTilde q = ∑ k, ketbra (fC q k) (eB q k) := by
  rw [UcheckTilde, Fintype.sum_prod_type]
  rfl

lemma Uplus_eq : Uplus q = ∑ k, ketbra (fP q k) (eB q k) := by
  rw [Uplus, Fintype.sum_prod_type]
  rfl

lemma dft_unitary : dftMat q ∈ Matrix.unitaryGroup (ZMod q) ℂ := by
  have h1 : (dftMat q)ᴴ * dftMat q = 1 := by
    ext m m'
    rw [Matrix.mul_apply, Matrix.one_apply, ← fourier_inner q m m', PiLp.inner_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [dftMat, fourierVec, RCLike.inner_apply, mul_comm]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  exact mul_eq_one_comm.mp h1

lemma swap_unitary : swapMat q ∈ Matrix.unitaryGroup (ZMod q × ZMod q) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [swapMat, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single x.swap]
  · by_cases h : x = y
    · subst h; simp
    · have : ¬ x.swap = y.swap := fun h' => h (by simpa using congrArg Prod.swap h')
      simp [this, h]
  · intro z _ hz
    simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Ucheck_unitary : Ucheck q ∈ Matrix.unitaryGroup (ZMod q × ZMod q) ℂ := by
  have hF : (dftMat q)ᴴ ∈ Matrix.unitaryGroup (ZMod q) ℂ := by
    have := dft_unitary (q := q)
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem this
  have hK : ((1 : Matrix (ZMod q) (ZMod q) ℂ) ⊗ₖ (dftMat q)ᴴ) ∈
      Matrix.unitaryGroup (ZMod q × ZMod q) ℂ :=
    Matrix.kronecker_mem_unitary (one_mem _) hF
  have hT : UcheckTilde q ∈ Matrix.unitaryGroup (ZMod q × ZMod q) ℂ := by
    rw [UcheckTilde_eq]
    exact (unitary_onb (eB q) (fC q) eB_on fC_on).1
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hK swap_unitary) hT

lemma tensor_sum {K L : Type} [Fintype K] [Fintype L] (a : K → ℂ) (x : K → EuclideanSpace ℂ (ZMod q))
    (b : L → ℂ) (y : L → EuclideanSpace ℂ (ZMod q)) :
    tensorVec (∑ j, a j • x j) (∑ k, b k • y k) = ∑ j, ∑ k, (a j * b k) • tensorVec (x j) (y k) := by
  ext ⟨i, i'⟩
  simp only [tensorVec, PiLp.toLp_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
  ring

lemma tensor_smul_left {ι₁ ι₂ : Type} (c : ℂ) (a : EuclideanSpace ℂ ι₁) (b : EuclideanSpace ℂ ι₂) :
    tensorVec (c • a) b = c • tensorVec a b := by
  ext ⟨i, i'⟩
  simp [tensorVec, mul_assoc]

lemma tensor_sum_left {K ι₁ ι₂ : Type} [Fintype K] (a : K → EuclideanSpace ℂ ι₁)
    (b : EuclideanSpace ℂ ι₂) : tensorVec (∑ k, a k) b = ∑ k, tensorVec (a k) b := by
  ext ⟨i, i'⟩
  simp [tensorVec, Finset.sum_mul]

lemma matApply_kron {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (A : Matrix ι₁ ι₁ ℂ)
    (B : Matrix ι₂ ι₂ ℂ) (a : EuclideanSpace ℂ ι₁) (b : EuclideanSpace ℂ ι₂) :
    matApply (A ⊗ₖ B) (tensorVec a b) = tensorVec (matApply A a) (matApply B b) := by
  ext ⟨i, i'⟩
  simp only [matApply, tensorVec, PiLp.toLp_apply, Matrix.mulVec, dotProduct,
    Matrix.kronecker_apply, Matrix.kroneckerMap_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
  ring

lemma matApply_swap (a b : EuclideanSpace ℂ (ZMod q)) :
    matApply (swapMat q) (tensorVec a b) = tensorVec b a := by
  ext ⟨i, i'⟩
  simp only [matApply, swapMat, tensorVec, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (i', i)]
  · simp [mul_comm]
  · intro z _ hz
    have : ¬ z = (i, i').swap := hz
    simp only [this, if_false, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma matApply_one {ι₁ : Type} [Fintype ι₁] [DecidableEq ι₁] (a : EuclideanSpace ℂ ι₁) :
    matApply (1 : Matrix ι₁ ι₁ ℂ) a = a := by
  ext i
  simp [matApply]

lemma matApply_dftH (m : ZMod q) :
    matApply (dftMat q)ᴴ (fourierVec q m) = EuclideanSpace.single m 1 := by
  ext i
  have h := fourier_inner q i m
  rw [PiLp.inner_apply] at h
  simp only [matApply, PiLp.toLp_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    dftMat, EuclideanSpace.single_apply]
  have e1 : ∑ k, star (fourierFn q i k) * (fourierVec q m).ofLp k =
      ∑ k, ⟪(fourierVec q i).ofLp k, (fourierVec q m).ofLp k⟫_ℂ := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp [fourierVec, RCLike.inner_apply, mul_comm]
  rw [e1, h]

lemma Ucheck_basis (j j' : ZMod q) :
    matApply (Ucheck q) (tensorVec (fourierVec q j) (fourierVec q j')) =
      tensorVec (fourierVec q (-j')) (EuclideanSpace.single (j + j') 1) := by
  rw [Ucheck, matApply_mul, matApply_mul]
  have h1 : matApply (UcheckTilde q) (tensorVec (fourierVec q j) (fourierVec q j')) =
      tensorVec (fourierVec q (j + j')) (fourierVec q (-j')) := by
    rw [UcheckTilde_eq]
    exact (unitary_onb (eB q) (fC q) eB_on fC_on).2 (j, j')
  rw [h1, matApply_swap, matApply_kron, matApply_one, matApply_dftH]

lemma matApply_vsum' {K ι₁ ι₂ : Type} [Fintype K] [Fintype ι₁] [Fintype ι₂] (U : Matrix ι₁ ι₂ ℂ)
    (X : K → EuclideanSpace ℂ ι₂) : matApply U (∑ k, X k) = ∑ k, matApply U (X k) := by
  ext i
  simp [matApply, Matrix.mulVec_sum]

lemma reindex_pairs {M : Type} [AddCommMonoid M] (F : ZMod q → ZMod q → M) :
    ∑ j, ∑ j', F j j' = ∑ m, ∑ k, F (m + k) (-k) := by
  let σ : ZMod q × ZMod q ≃ ZMod q × ZMod q :=
    { toFun := fun p => (p.1 + p.2, -p.2)
      invFun := fun p => (p.1 + p.2, -p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h := Equiv.sum_comp σ (fun p => F p.1 p.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  exact h.symm

lemma ketbra_sum {K L : Type} [Fintype K] [Fintype L] {ι₁ : Type} [Fintype ι₁]
    (a : K → ℂ) (X : K → EuclideanSpace ℂ ι₁) (b : L → ℂ) (Y : L → EuclideanSpace ℂ ι₁) :
    ketbra (∑ k, a k • X k) (∑ k, b k • Y k) =
      ∑ k, ∑ k', (a k * conj (b k')) • ketbra (X k) (Y k') := by
  ext i j
  simp only [ketbra, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, map_sum, map_mul, Matrix.sum_apply, Matrix.smul_apply]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun k' _ => ?_))
  ring

lemma conj_ketbra {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (U : Matrix ι₁ ι₂ ℂ)
    (a b : EuclideanSpace ℂ ι₂) : U * ketbra a b * Uᴴ = ketbra (matApply U a) (matApply U b) := by
  ext i j
  simp only [ketbra, matApply, Matrix.mul_apply, Matrix.conjTranspose_apply, PiLp.toLp_apply,
    Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun k' _ => ?_))
  simp only [RCLike.star_def]
  ring

lemma pureDM_kron {ι₁ ι₂ : Type} (a : EuclideanSpace ℂ ι₁) (b : EuclideanSpace ℂ ι₂) :
    pureDM a ⊗ₖ pureDM b = ketbra (tensorVec a b) (tensorVec a b) := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  simp only [pureDM, ketbra, tensorVec, Matrix.kronecker_apply, Matrix.kroneckerMap_apply,
    PiLp.toLp_apply, map_mul]
  ring

lemma ketbra_single {ι₁ : Type} (φ : EuclideanSpace ℂ ι₁) (m : ZMod q) :
    ketbra (tensorVec φ (EuclideanSpace.single m 1)) (tensorVec φ (EuclideanSpace.single m 1)) =
      pureDM φ ⊗ₖ Matrix.single m m (1 : ℂ) := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  simp only [pureDM, ketbra, tensorVec, Matrix.kronecker_apply, Matrix.kroneckerMap_apply,
    PiLp.toLp_apply, map_mul, Matrix.single_apply, EuclideanSpace.single_apply]
  by_cases h1 : i' = m <;> by_cases h2 : j' = m
  · subst h1; subst h2; simp
  · have h2' : ¬ i' = j' := fun h => h2 (h ▸ h1)
    have h3 : ¬ m = j' := fun h => h2 h.symm
    simp [h1, h2, h3]
  · have h3 : ¬ m = i' := fun h => h1 h.symm
    simp [h1, h2, h3]
  · have h3 : ¬ m = i' := fun h => h1 h.symm
    simp [h1, h2, h3]

/-- The character sum collapses the double sum over the herald. -/
lemma herald_collapse {ι₁ : Type} [Fintype ι₁] (T : ZMod q → EuclideanSpace ℂ ι₁) :
    (1 / (q : ℂ)) • ∑ u : ZMod q, ketbra (∑ m, rou q (-(u * m)) • T m)
        (∑ m, rou q (-(u * m)) • T m) = ∑ m, ketbra (T m) (T m) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  simp_rw [ketbra_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single m]
  · have h : ∀ u : ZMod q, rou q (-(u * m)) * conj (rou q (-(u * m))) = 1 := by
      intro u
      rw [rou_conj, neg_neg, ← rou_add, show -(u * m) + u * m = 0 by ring, rou_zero]
    simp_rw [h, one_smul]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul ℂ q, smul_smul,
      mul_one_div_cancel hq0, one_smul]
  · intro b _ hb
    have h : ∀ u : ZMod q, rou q (-(u * m)) * conj (rou q (-(u * b))) = rou q ((b - m) * u) := by
      intro u
      rw [rou_conj, neg_neg, ← rou_add]
      congr 1
      ring
    simp_rw [h, smul_smul]
    rw [← Finset.sum_smul, ← Finset.mul_sum, sum_rou, if_neg (sub_ne_zero.mpr hb), mul_zero,
      zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The check-node output vectors `φ̃_m` (unnormalised). -/
noncomputable def phiT (lam₁ lam₂ : ZMod q → ℝ) (l m : ZMod q) : EuclideanSpace ℂ (ZMod q) :=
  ∑ k, ((((Real.sqrt (lam₁ (m + k) * lam₂ (-k)) : ℝ) : ℂ) / q * rou q (-(l * k)))) •
    fourierVec q k

lemma Ucheck_canon (lam₁ lam₂ : ZMod q → ℝ) (h₁ : ∀ j, 0 ≤ lam₁ j) (u l : ZMod q) :
    matApply (Ucheck q) (tensorVec (canonState lam₁ u) (canonState lam₂ (u - l))) =
      ∑ m, rou q (-(u * m)) • tensorVec (phiT lam₁ lam₂ l m) (EuclideanSpace.single m 1) := by
  unfold canonState
  rw [tensor_sum, matApply_vsum']
  simp_rw [matApply_vsum', matApply_vsmul, Ucheck_basis]
  rw [reindex_pairs]
  simp only [neg_neg, add_neg_cancel_right]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  unfold phiT
  rw [tensor_sum_left, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [tensor_smul_left, smul_smul]
  congr 1
  rw [Real.sqrt_mul (h₁ _), Complex.ofReal_mul]
  have e : rou q (-(u * (m + k))) * rou q (-((u - l) * -k)) =
      rou q (-(u * m)) * rou q (-(l * k)) := by
    rw [← rou_add, ← rou_add]
    congr 1
    ring
  have hs := sqrt_q_sq q
  calc ((Real.sqrt (lam₁ (m + k)) : ℝ) : ℂ) * rou q (-(u * (m + k))) / ((Real.sqrt q : ℝ) : ℂ) *
        (((Real.sqrt (lam₂ (-k)) : ℝ) : ℂ) * rou q (-((u - l) * -k)) / ((Real.sqrt q : ℝ) : ℂ))
      = (((Real.sqrt (lam₁ (m + k)) : ℝ) : ℂ) * ((Real.sqrt (lam₂ (-k)) : ℝ) : ℂ)) *
          (rou q (-(u * (m + k))) * rou q (-((u - l) * -k))) /
          (((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ)) := by ring
    _ = _ := by rw [e, hs]; ring

lemma pureDM_smul {ι₁ : Type} (c : ℂ) (φ : EuclideanSpace ℂ ι₁) :
    pureDM (c • φ) = (c * conj c) • pureDM φ := by
  ext i j
  simp [pureDM]
  ring

lemma phiT_pureDM (lam₁ lam₂ : ZMod q → ℝ) (h₁ : ∀ j, 0 ≤ lam₁ j) (h₂ : ∀ j, 0 ≤ lam₂ j)
    (l m : ZMod q) :
    pureDM (phiT lam₁ lam₂ l m) =
      ((checkWeight lam₁ lam₂ m : ℝ) : ℂ) • pureDM (canonState (checkEigen lam₁ lam₂ m) l) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hx : ∀ k, 0 ≤ lam₁ (m + k) * lam₂ (-k) := fun k => mul_nonneg (h₁ _) (h₂ _)
  have hP : 0 ≤ checkWeight lam₁ lam₂ m := by
    unfold checkWeight
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg (fun k _ => hx k)
  rcases hP.eq_or_lt with hP0 | hPpos
  · -- zero weight: all products vanish
    have hz : ∀ k, lam₁ (m + k) * lam₂ (-k) = 0 := by
      have hsum : ∑ k, lam₁ (m + k) * lam₂ (-k) = 0 := by
        have := hP0.symm
        unfold checkWeight at this
        rcases mul_eq_zero.mp this with h | h
        · exfalso
          have : (0 : ℝ) < 1 / (q : ℝ) ^ 2 := by positivity
          linarith
        · exact h
      intro k
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hx k)).mp hsum k (Finset.mem_univ k)
    have hphi : phiT lam₁ lam₂ l m = 0 := by
      unfold phiT
      apply Finset.sum_eq_zero
      intro k _
      rw [hz k, Real.sqrt_zero]
      simp
    rw [hphi, ← hP0]
    ext i j
    simp [pureDM]
  · -- positive weight
    set P := checkWeight lam₁ lam₂ m with hPdef
    have hphi : phiT lam₁ lam₂ l m =
        ((Real.sqrt P : ℝ) : ℂ) • canonState (checkEigen lam₁ lam₂ m) l := by
      unfold phiT canonState
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [smul_smul]
      congr 1
      have key : Real.sqrt P * Real.sqrt (checkEigen lam₁ lam₂ m k) / Real.sqrt q =
          Real.sqrt (lam₁ (m + k) * lam₂ (-k)) / q := by
        rw [← Real.sqrt_mul hPpos.le]
        have e1 : P * checkEigen lam₁ lam₂ m k = lam₁ (m + k) * lam₂ (-k) / q := by
          unfold checkEigen
          rw [← hPdef]
          field_simp
        rw [e1, Real.sqrt_div' _ hq.le, div_div, Real.mul_self_sqrt hq.le]
      have key' : ((Real.sqrt P : ℝ) : ℂ) * ((Real.sqrt (checkEigen lam₁ lam₂ m k) : ℝ) : ℂ) /
          ((Real.sqrt q : ℝ) : ℂ) = ((Real.sqrt (lam₁ (m + k) * lam₂ (-k)) : ℝ) : ℂ) / q := by
        have := congrArg (fun x : ℝ => (x : ℂ)) key
        push_cast at this
        exact this
      calc ((Real.sqrt (lam₁ (m + k) * lam₂ (-k)) : ℝ) : ℂ) / q * rou q (-(l * k))
          = ((Real.sqrt P : ℝ) : ℂ) * ((Real.sqrt (checkEigen lam₁ lam₂ m k) : ℝ) : ℂ) /
              ((Real.sqrt q : ℝ) : ℂ) * rou q (-(l * k)) := by rw [key']
        _ = _ := by ring
    rw [hphi, pureDM_smul]
    congr 1
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hPpos.le]

lemma part4 (lam₁ lam₂ : ZMod q → ℝ) (h₁ : IsEigenListVec lam₁) (h₂ : IsEigenListVec lam₂)
    (l : ZMod q) :
    Ucheck q * checkComb (pureChan (canonState lam₁)) (pureChan (canonState lam₂)) l *
        (Ucheck q)ᴴ =
      heraldOut (checkWeight lam₁ lam₂) (fun m => canonState (checkEigen lam₁ lam₂ m)) l := by
  have hcc : checkComb (pureChan (canonState lam₁)) (pureChan (canonState lam₂)) l =
      (1 / (q : ℂ)) • ∑ u, ketbra (tensorVec (canonState lam₁ u) (canonState lam₂ (u - l)))
        (tensorVec (canonState lam₁ u) (canonState lam₂ (u - l))) := by
    simp only [checkComb, pureChan, pureDM_kron]
  rw [hcc, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  simp_rw [conj_ketbra, Ucheck_canon lam₁ lam₂ h₁.1]
  rw [herald_collapse]
  simp_rw [ketbra_single]
  unfold heraldOut
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [← Matrix.smul_kronecker, phiT_pureDM lam₁ lam₂ h₁.1 h₂.1]

lemma Uplus_basis (j j' : ZMod q) :
    matApply (Uplus q) (tensorVec (fourierVec q j) (fourierVec q j')) =
      tensorVec (fourierVec q (j + j')) (fourierVec q j') := by
  rw [Uplus_eq]
  exact (unitary_onb (eB q) (fP q) eB_on fP_on).2 (j, j')

lemma Uplus_unitary : Uplus q ∈ Matrix.unitaryGroup (ZMod q × ZMod q) ℂ := by
  rw [Uplus_eq]
  exact (unitary_onb (eB q) (fP q) eB_on fP_on).1

lemma tensor_smul_right {ι₁ ι₂ : Type} (c : ℂ) (a : EuclideanSpace ℂ ι₁) (b : EuclideanSpace ℂ ι₂) :
    tensorVec a (c • b) = c • tensorVec a b := by
  ext ⟨i, i'⟩
  simp [tensorVec]
  ring

lemma tensor_sum_right {K ι₁ ι₂ : Type} [Fintype K] (a : EuclideanSpace ℂ ι₁)
    (b : K → EuclideanSpace ℂ ι₂) : tensorVec a (∑ k, b k) = ∑ k, tensorVec a (b k) := by
  ext ⟨i, i'⟩
  simp [tensorVec, Finset.mul_sum]

lemma matApply_sub {ι₁ ι₂ : Type} [Fintype ι₂] (U V : Matrix ι₁ ι₂ ℂ) (v : EuclideanSpace ℂ ι₂) :
    matApply (U - V) v = matApply U v - matApply V v := by
  ext i
  simp [matApply, Matrix.sub_mulVec]

lemma ket0_inner : ⟪ket0 q, ket0 q⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K]
  simp [ket0]

lemma householder_unitary (ζ : EuclideanSpace ℂ (ZMod q)) :
    householderToZero ζ ∈ Matrix.unitaryGroup (ZMod q) ℂ := by
  unfold householderToZero
  split_ifs with h
  · exact one_mem _
  · set w : EuclideanSpace ℂ (ZMod q) := (((‖ζ - ket0 q‖)⁻¹ : ℝ) : ℂ) • (ζ - ket0 q) with hw
    have hs : ‖ζ - ket0 q‖ ≠ 0 := by
      rw [norm_ne_zero_iff, sub_ne_zero]
      exact h
    have hw1 : ⟪w, w⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hw, norm_smul]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
      rw [inv_mul_cancel₀ hs]
      simp
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, Matrix.conjTranspose_smul, ketbra_conjTranspose]
    have h2 : star (2 : ℂ) = 2 := by simp
    rw [h2, sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul, ketbra_mul_ketbra, hw1, one_smul, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring

lemma Ucontrol_unitary (lam₁ lam₂ : ZMod q → ℝ) :
    Ucontrol lam₁ lam₂ ∈ Matrix.unitaryGroup (ZMod q × ZMod q) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  unfold Ucontrol
  rw [Matrix.conjTranspose_sum, Finset.sum_mul_sum]
  simp_rw [Matrix.conjTranspose_kronecker, ketbra_conjTranspose, ← Matrix.mul_kronecker_mul,
    ketbra_mul_ketbra, fourier_inner]
  have h : ∀ k k' : ZMod q,
      ((if k = k' then (1 : ℂ) else 0) • ketbra (fourierVec q k) (fourierVec q k')) ⊗ₖ
        (householderToZero (zeta lam₁ lam₂ k) * (householderToZero (zeta lam₁ lam₂ k'))ᴴ) =
      if k = k' then ketbra (fourierVec q k) (fourierVec q k) ⊗ₖ (1 : Matrix (ZMod q) (ZMod q) ℂ)
        else 0 := by
    intro k k'
    split_ifs with hk
    · subst hk
      rw [one_smul]
      congr 1
      have := householder_unitary (zeta lam₁ lam₂ k)
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at this
      exact this
    · rw [zero_smul, Matrix.zero_kronecker]
  simp_rw [h]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hc := complete (fun k => fourierVec q k) (fun k k' => fourier_inner q k k')
  have hs : ∑ k, ketbra (fourierVec q k) (fourierVec q k) ⊗ₖ (1 : Matrix (ZMod q) (ZMod q) ℂ) =
      (∑ k, ketbra (fourierVec q k) (fourierVec q k)) ⊗ₖ (1 : Matrix (ZMod q) (ZMod q) ℂ) := by
    ext ⟨i, i'⟩ ⟨j, j'⟩
    simp [Matrix.sum_apply, Matrix.kronecker_apply, Finset.sum_mul]
  rw [hs, hc, Matrix.one_kronecker_one]

lemma reindex_sub {M : Type} [AddCommMonoid M] (F : ZMod q → ZMod q → M) :
    ∑ j, ∑ j', F j j' = ∑ k, ∑ j', F (k - j') j' := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun k j' => F (k - j') j')]
  refine Finset.sum_congr rfl (fun j' _ => ?_)
  exact (Fintype.sum_equiv (Equiv.subRight j') _ _ (fun _ => rfl)).symm.trans (by simp)

lemma Uplus_canon (lam₁ lam₂ : ZMod q → ℝ) (h₁ : ∀ j, 0 ≤ lam₁ j) (u : ZMod q) :
    matApply (Uplus q) (tensorVec (canonState lam₁ u) (canonState lam₂ u)) =
      ∑ k, (rou q (-(u * k)) / q) • tensorVec (fourierVec q k) (zetaTilde lam₁ lam₂ k) := by
  unfold canonState
  rw [tensor_sum, matApply_vsum']
  simp_rw [matApply_vsum', matApply_vsmul, Uplus_basis]
  rw [reindex_sub]
  simp only [sub_add_cancel]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold zetaTilde
  rw [tensor_sum_right, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j' _ => ?_)
  rw [tensor_smul_right, smul_smul]
  congr 1
  rw [Real.sqrt_mul (h₁ _), Complex.ofReal_mul]
  have e : rou q (-(u * (k - j'))) * rou q (-(u * j')) = rou q (-(u * k)) := by
    rw [← rou_add]
    congr 1
    ring
  have hs := sqrt_q_sq q
  calc ((Real.sqrt (lam₁ (k - j')) : ℝ) : ℂ) * rou q (-(u * (k - j'))) / ((Real.sqrt q : ℝ) : ℂ) *
        (((Real.sqrt (lam₂ j') : ℝ) : ℂ) * rou q (-(u * j')) / ((Real.sqrt q : ℝ) : ℂ))
      = (((Real.sqrt (lam₁ (k - j')) : ℝ) : ℂ) * ((Real.sqrt (lam₂ j') : ℝ) : ℂ)) *
          (rou q (-(u * (k - j'))) * rou q (-(u * j'))) /
          (((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ)) := by ring
    _ = _ := by rw [e, hs]; ring

lemma Ucontrol_apply (lam₁ lam₂ : ZMod q → ℝ) (k : ZMod q) (X : EuclideanSpace ℂ (ZMod q)) :
    matApply (Ucontrol lam₁ lam₂) (tensorVec (fourierVec q k) X) =
      tensorVec (fourierVec q k) (matApply (householderToZero (zeta lam₁ lam₂ k)) X) := by
  unfold Ucontrol
  rw [matApply_sum]
  simp_rw [matApply_kron, matApply_ketbra, fourier_inner, tensor_smul_left]
  rw [Finset.sum_eq_single k]
  · rw [if_pos rfl, one_smul]
  · intro b _ hb
    rw [if_neg hb, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma inner_fourier_sum (q : ℕ) [NeZero q] (a b : ZMod q → ℂ) :
    ⟪∑ j, a j • fourierVec q j, ∑ k, b k • fourierVec q k⟫_ℂ = ∑ j, conj (a j) * b j := by
  rw [sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, fourier_inner]
  simp [mul_ite]


lemma householder_unit (ζ : EuclideanSpace ℂ (ZMod q)) (hζ1 : ⟪ζ, ζ⟫_ℂ = 1) (b : ℝ)
    (hb : ⟪ket0 q, ζ⟫_ℂ = b) : matApply (householderToZero ζ) ζ = ket0 q := by
  unfold householderToZero
  split_ifs with hz
  · rw [matApply_one, hz]
  · have hζe : ⟪ζ, ket0 q⟫_ℂ = (b : ℂ) := by
      rw [← inner_conj_symm, hb, Complex.conj_ofReal]
    have hn : ((‖ζ - ket0 q‖ : ℝ) : ℂ) ^ 2 = ⟪ζ - ket0 q, ζ - ket0 q⟫_ℂ :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (ζ - ket0 q)).symm
    generalize hsd : ‖ζ - ket0 q‖ = s at hn ⊢
    have hs : s ≠ 0 := by
      rw [← hsd, norm_ne_zero_iff, sub_ne_zero]
      exact hz
    have hs2 : s ^ 2 = 2 - 2 * b := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hζ1, hb, hζe, ket0_inner] at hn
      have h2 : ((s ^ 2 : ℝ) : ℂ) = ((2 - 2 * b : ℝ) : ℂ) := by
        push_cast
        rw [hn]
        ring
      exact Complex.ofReal_injective h2
    rw [matApply_sub, matApply_one, matApply_smul, matApply_ketbra]
    have hwζ : ⟪(((s)⁻¹ : ℝ) : ℂ) • (ζ - ket0 q), ζ⟫_ℂ = ((s⁻¹ * (1 - b) : ℝ) : ℂ) := by
      rw [inner_smul_left, inner_sub_left, hζ1, hb, Complex.conj_ofReal]
      push_cast
      ring
    rw [hwζ, smul_smul, smul_smul]
    have hcoef : (2 : ℂ) * (((s⁻¹ * (1 - b)) : ℝ) : ℂ) * (((s)⁻¹ : ℝ) : ℂ) = 1 := by
      have : (2 : ℝ) * (s⁻¹ * (1 - b)) * s⁻¹ = 1 := by
        field_simp
        nlinarith [hs2]
      exact_mod_cast this
    rw [hcoef, one_smul, sub_sub_cancel]

lemma householder_apply (ζt : EuclideanSpace ℂ (ZMod q)) (t : ℝ) (ht : ⟪ket0 q, ζt⟫_ℂ = t) :
    matApply (householderToZero ((((‖ζt‖)⁻¹ : ℝ) : ℂ) • ζt)) ζt = ((‖ζt‖ : ℝ) : ℂ) • ket0 q := by
  by_cases h0 : ζt = 0
  · subst h0
    ext i
    simp [matApply]
  have hr0 : ‖ζt‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have hζt : ζt = ((‖ζt‖ : ℝ) : ℂ) • ((((‖ζt‖)⁻¹ : ℝ) : ℂ) • ζt) := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr0, Complex.ofReal_one, one_smul]
  have hζ1 : ⟪((((‖ζt‖)⁻¹ : ℝ) : ℂ) • ζt), ((((‖ζt‖)⁻¹ : ℝ) : ℂ) • ζt)⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_smul]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
    rw [inv_mul_cancel₀ hr0]
    simp
  have hb : ⟪ket0 q, ((((‖ζt‖)⁻¹ : ℝ) : ℂ) • ζt)⟫_ℂ = ((‖ζt‖⁻¹ * t : ℝ) : ℂ) := by
    rw [inner_smul_right, ht]
    push_cast
    ring
  have key := householder_unit _ hζ1 _ hb
  have e : matApply (householderToZero ((((‖ζt‖)⁻¹ : ℝ) : ℂ) • ζt)) ζt =
      matApply (householderToZero ((((‖ζt‖)⁻¹ : ℝ) : ℂ) • ζt))
        (((‖ζt‖ : ℝ) : ℂ) • ((((‖ζt‖)⁻¹ : ℝ) : ℂ) • ζt)) := by
    rw [← hζt]
  rw [e, matApply_vsmul, key]

lemma zetaTilde_ket0 (lam₁ lam₂ : ZMod q → ℝ) (k : ZMod q) :
    ⟪ket0 q, zetaTilde lam₁ lam₂ k⟫_ℂ =
      ((∑ j, Real.sqrt (lam₁ (k - j) * lam₂ j) / Real.sqrt q : ℝ) : ℂ) := by
  unfold zetaTilde ket0
  rw [inner_sum]
  push_cast
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [inner_smul_right, EuclideanSpace.inner_single_left]
  simp [fourierVec, fourierFn, rou_zero, div_eq_mul_inv]

lemma norm_zetaTilde (lam₁ lam₂ : ZMod q → ℝ) (h₁ : ∀ j, 0 ≤ lam₁ j) (h₂ : ∀ j, 0 ≤ lam₂ j)
    (k : ZMod q) : ‖zetaTilde lam₁ lam₂ k‖ = Real.sqrt (q * bitEigen lam₁ lam₂ k) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hx : ∀ j, 0 ≤ lam₁ (k - j) * lam₂ j := fun j => mul_nonneg (h₁ _) (h₂ _)
  have h1 : ⟪zetaTilde lam₁ lam₂ k, zetaTilde lam₁ lam₂ k⟫_ℂ =
      ((∑ j, lam₁ (k - j) * lam₂ j : ℝ) : ℂ) := by
    unfold zetaTilde
    rw [inner_fourier_sum]
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hx j)]
    push_cast
    ring
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖zetaTilde lam₁ lam₂ k‖ ^ 2 = ∑ j, lam₁ (k - j) * lam₂ j := by
    have : ((‖zetaTilde lam₁ lam₂ k‖ ^ 2 : ℝ) : ℂ) = ((∑ j, lam₁ (k - j) * lam₂ j : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow]
      exact h1
    exact Complex.ofReal_injective this
  have h3 : (q : ℝ) * bitEigen lam₁ lam₂ k = ∑ j, lam₁ (k - j) * lam₂ j := by
    unfold bitEigen
    rw [← mul_assoc, mul_one_div_cancel hq0, one_mul]
    exact Fintype.sum_equiv (Equiv.subLeft k) _ _ (fun j => by simp [mul_comm])
  rw [h3, ← h2, Real.sqrt_sq (norm_nonneg _)]

lemma part6 (lam₁ lam₂ : ZMod q → ℝ) (h₁ : IsEigenListVec lam₁) (h₂ : IsEigenListVec lam₂) :
    Ubit lam₁ lam₂ ∈ Matrix.unitaryGroup (ZMod q × ZMod q) ℂ ∧
      ∀ u : ZMod q,
        matApply (Ubit lam₁ lam₂) (tensorVec (canonState lam₁ u) (canonState lam₂ u)) =
          tensorVec (canonState (bitEigen lam₁ lam₂) u) (ket0 q) := by
  refine ⟨Submonoid.mul_mem _ (Ucontrol_unitary lam₁ lam₂) Uplus_unitary, fun u => ?_⟩
  rw [Ubit, matApply_mul, Uplus_canon lam₁ lam₂ h₁.1, matApply_vsum]
  simp_rw [Ucontrol_apply]
  have hH : ∀ k, matApply (householderToZero (zeta lam₁ lam₂ k)) (zetaTilde lam₁ lam₂ k) =
      ((‖zetaTilde lam₁ lam₂ k‖ : ℝ) : ℂ) • ket0 q := fun k =>
    householder_apply _ _ (zetaTilde_ket0 lam₁ lam₂ k)
  simp_rw [hH, tensor_smul_right, smul_smul]
  unfold canonState
  rw [tensor_sum_left]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [tensor_smul_left]
  congr 1
  rw [norm_zetaTilde lam₁ lam₂ h₁.1 h₂.1, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul]
  have hs := sqrt_q_sq q
  have hsq0 : ((Real.sqrt q : ℝ) : ℂ) ≠ 0 := by
    intro h; rw [h, zero_mul] at hs
    exact (Nat.cast_ne_zero.mpr (NeZero.ne q)) hs.symm
  rw [← hs]
  field_simp

end fourier

end BU

open BU in
/-- arXiv:2601.21330v1, Section III-A, Eqs. (2)–(3) (PDF pp. 3–4): the explicit BPQM unitaries on the
canonical states of Eq. (1).

1. `Ũ^⊞` satisfies Eq. (2), `Ũ^⊞(|v_j⟩ ⊗ |v_{j'}⟩) = |v_{j+j'}⟩ ⊗ |v_{−j'}⟩`, and `Ũ^⊞` and
   `U^⊞ = (I ⊗ F†) SWAP Ũ^⊞` are unitary.
2. The channel-independent check-node unitary converts the check-node combined channel into the
   heralded mixture of Lemma 12: for all admissible eigen lists `λ₁, λ₂` and every `l`,
   `U^⊞ [W₁ ⊞ W₂](l) U^⊞† = Σ_m p^⊞_m |ψ^{(⊞,m)}_l⟩⟨ψ^{(⊞,m)}_l| ⊗ |m⟩⟨m|`.
3. `U₊(|v_j⟩ ⊗ |v_{j'}⟩) = |v_{j+j'}⟩ ⊗ |v_{j'}⟩`, and for all admissible `λ₁, λ₂` the bit-node unitary
   `U^⊛_{λ₁,λ₂} = U^{control}_{λ₁,λ₂} U₊` is unitary and satisfies Eq. (3):
   `U^⊛_{λ₁,λ₂}(|ψ^{(1)}_u⟩ ⊗ |ψ^{(2)}_u⟩) = |ψ^⊛_u⟩ ⊗ |0⟩` for every `u`. -/
theorem solution {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    (∀ j j' : ZMod q, matApply (UcheckTilde q) (tensorVec (fourierVec q j) (fourierVec q j')) =
      tensorVec (fourierVec q (j + j')) (fourierVec q (-j'))) ∧
    UcheckTilde q ∈ Matrix.unitaryGroup (ZMod q × ZMod q) ℂ ∧
    Ucheck q ∈ Matrix.unitaryGroup (ZMod q × ZMod q) ℂ ∧
    (∀ lam₁ lam₂ : ZMod q → ℝ, IsEigenListVec lam₁ → IsEigenListVec lam₂ → ∀ l : ZMod q,
      Ucheck q * checkComb (pureChan (canonState lam₁)) (pureChan (canonState lam₂)) l *
          (Ucheck q)ᴴ =
        heraldOut (checkWeight lam₁ lam₂) (fun m => canonState (checkEigen lam₁ lam₂ m)) l) ∧
    (∀ j j' : ZMod q, matApply (Uplus q) (tensorVec (fourierVec q j) (fourierVec q j')) =
      tensorVec (fourierVec q (j + j')) (fourierVec q j')) ∧
    (∀ lam₁ lam₂ : ZMod q → ℝ, IsEigenListVec lam₁ → IsEigenListVec lam₂ →
      Ubit lam₁ lam₂ ∈ Matrix.unitaryGroup (ZMod q × ZMod q) ℂ ∧
      ∀ u : ZMod q,
        matApply (Ubit lam₁ lam₂) (tensorVec (canonState lam₁ u) (canonState lam₂ u)) =
          tensorVec (canonState (bitEigen lam₁ lam₂) u) (ket0 q)) := by
  refine ⟨fun j j' => ?_, ?_, Ucheck_unitary, fun lam₁ lam₂ h₁ h₂ l => part4 lam₁ lam₂ h₁ h₂ l,
    fun j j' => Uplus_basis j j', fun lam₁ lam₂ h₁ h₂ => part6 lam₁ lam₂ h₁ h₂⟩
  · rw [UcheckTilde_eq]
    exact (unitary_onb (eB q) (fC q) eB_on fC_on).2 (j, j')
  · rw [UcheckTilde_eq]
    exact (unitary_onb (eB q) (fC q) eB_on fC_on).1
