-- Prove2me | solution 1 for NestedCollisionTS.lemma_8_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:17:57.937657+00:00
-- url     : https://prove2.me/submissions/07199610-4982-455c-b938-edd9840220b6

import Mathlib
import Definitions.hex_a9.hex_9a.Def_NestedCollisionTS_Advice

set_option autoImplicit false

open NestedCollisionTS
open scoped ComplexOrder

namespace N84

open Matrix

section unitary
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma permMat_mem (σ : ι ≃ ι) : permMat σ ∈ unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_apply, permMat, Matrix.of_apply, Matrix.one_apply]
  have h : ∀ x : ι, (if i = σ x then (1 : ℂ) else 0) * star (if j = σ x then (1 : ℂ) else 0) =
      if x = σ.symm i then (if j = i then 1 else 0) else 0 := by
    intro x
    by_cases hx : x = σ.symm i
    · subst hx; simp
    · have : i ≠ σ x := by
        intro h; apply hx; rw [h, Equiv.symm_apply_apply]
      simp [this, hx]
  rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_ite_eq']
  simp [eq_comm]

lemma diagonal_mem (f : ι → ℂ) (hf : ∀ i, f i * star (f i) = 1) :
    diagonal f ∈ unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  have : (fun i => f i * (star f) i) = fun _ => (1 : ℂ) := by
    funext i; exact hf i
  rw [this, Matrix.diagonal_one]

lemma kron_one_mem {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (U : Matrix α α ℂ) (hU : U ∈ unitaryGroup α ℂ) :
    (Matrix.of fun (i j : α × β) => if i.2 = j.2 then U i.1 j.1 else 0) ∈
      unitaryGroup (α × β) ℂ := by
  have heq : (Matrix.of fun (i j : α × β) => if i.2 = j.2 then U i.1 j.1 else 0) =
      Matrix.kroneckerMap (· * ·) U (1 : Matrix β β ℂ) := by
    ext i j
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [heq, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU
  rw [hU, Matrix.one_kronecker_one]

lemma submatrix_mem {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (K : Matrix α α ℂ) (hK : K ∈ unitaryGroup α ℂ) (e : β ≃ α) :
    K.submatrix e e ∈ unitaryGroup β ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hK
  rw [hK, Matrix.submatrix_one_equiv]

end unitary

section steps
variable {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ}

lemma sgn_mul_star {k : ℕ} (a b : Fin (2 ^ k)) : sgn a b * star (sgn a b) = 1 := by
  unfold sgn
  rw [star_pow, star_neg, star_one, ← mul_pow]
  simp

lemma matStd_mem {Wk : Type} [Fintype Wk] [DecidableEq Wk] (s : AStep Wk M l n) :
    s.matStd ∈ unitaryGroup (Sys8 Wk (DStd M n) M l) ℂ := by
  cases s with
  | unitary U hU => exact kron_one_mem U hU
  | qH p =>
    apply diagonal_mem
    intro i
    split
    · exact sgn_mul_star _ _
    · simp
  | out p => exact permMat_mem _

lemma foldl_mem {Wk : Type} [Fintype Wk] [DecidableEq Wk] (L : List (AStep Wk M l n))
    (acc : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ)
    (hacc : acc ∈ unitaryGroup (Sys8 Wk (DStd M n) M l) ℂ) :
    L.foldl (fun acc s => s.matStd * acc) acc ∈ unitaryGroup (Sys8 Wk (DStd M n) M l) ℂ := by
  induction L generalizing acc with
  | nil => simpa using hacc
  | cons s L ih =>
    simp only [List.foldl_cons]
    exact ih _ (Submonoid.mul_mem _ (matStd_mem s) hacc)

lemma op_mem (A' : AdvAlg Q M l n) :
    A'.op ∈ unitaryGroup (Sys8 (Q × A'.A) (DStd M n) M l) ℂ :=
  foldl_mem _ 1 (Submonoid.one_mem _)

lemma storeMat_mem {Wk Dr : Type} [Fintype Wk] [DecidableEq Wk] [Fintype Dr] [DecidableEq Dr] :
    (storeMat : Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ) ∈ unitaryGroup (Sys8 Wk Dr M l) ℂ :=
  permMat_mem _

lemma genMat_real [NeZero M] (hm : (Fintype.card (Tup M l) : ℝ) ≠ 1) :
    ∀ x z : Tup M l,
      ∑ y : Tup M l, ((if x = y then 1 else 0 : ℝ) -
          ((if x = tup0 then 1 else 0) - (Real.sqrt (Fintype.card (Tup M l)))⁻¹) *
          ((if y = tup0 then 1 else 0) - (Real.sqrt (Fintype.card (Tup M l)))⁻¹) /
          (1 - (Real.sqrt (Fintype.card (Tup M l)))⁻¹)) *
        ((if z = y then 1 else 0 : ℝ) -
          ((if z = tup0 then 1 else 0) - (Real.sqrt (Fintype.card (Tup M l)))⁻¹) *
          ((if y = tup0 then 1 else 0) - (Real.sqrt (Fintype.card (Tup M l)))⁻¹) /
          (1 - (Real.sqrt (Fintype.card (Tup M l)))⁻¹)) = if x = z then 1 else 0 := by
  set m : ℝ := (Fintype.card (Tup M l) : ℝ) with hm_def
  set s : ℝ := (Real.sqrt m)⁻¹ with hs_def
  have hm1 : 1 ≤ m := by
    rw [hm_def]
    have : 0 < Fintype.card (Tup M l) := Fintype.card_pos
    exact_mod_cast this
  have hm2 : 1 < m := lt_of_le_of_ne hm1 (Ne.symm hm)
  have hsqrt : 1 < Real.sqrt m := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hm2
  have hs_lt : s < 1 := by rw [hs_def]; exact inv_lt_one_of_one_lt₀ hsqrt
  have hs1 : 1 - s ≠ 0 := by linarith
  have hss : s ^ 2 * m = 1 := by
    rw [hs_def, inv_pow, Real.sq_sqrt (by linarith)]; field_simp
  set v : Tup M l → ℝ := fun y => (if y = tup0 then 1 else 0) - s with hv_def
  have hS2 : ∑ y, v y ^ 2 = 2 * (1 - s) := by
    have h1 : ∀ y, v y ^ 2 = (if y = tup0 then (1 - s) ^ 2 - s ^ 2 else 0) + s ^ 2 := by
      intro y; by_cases hy : y = tup0 <;> simp [hv_def, hy]
    rw [Finset.sum_congr rfl (fun y _ => h1 y), Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hm_def]
    nlinarith [hss]
  intro x z
  have e : ∀ y, ((if x = y then 1 else 0 : ℝ) - v x * v y / (1 - s)) *
      ((if z = y then 1 else 0 : ℝ) - v z * v y / (1 - s)) =
      (if x = y then 1 else 0 : ℝ) * (if z = y then 1 else 0 : ℝ) -
        (if x = y then 1 else 0 : ℝ) * (v z * v y / (1 - s)) -
        (if z = y then 1 else 0 : ℝ) * (v x * v y / (1 - s)) +
        v x * v z / (1 - s) ^ 2 * v y ^ 2 := by
    intro y; field_simp; ring
  show ∑ y : Tup M l, ((if x = y then 1 else 0 : ℝ) - v x * v y / (1 - s)) *
      ((if z = y then 1 else 0 : ℝ) - v z * v y / (1 - s)) = if x = z then 1 else 0
  rw [Finset.sum_congr rfl (fun y _ => e y), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hS2]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases hxz : x = z
  · subst hxz; simp only [if_true]; field_simp; ring
  · simp only [hxz, if_false, Ne.symm hxz]; field_simp; ring

lemma genMat_mem [NeZero M] :
    (genMat : Matrix (Tup M l) (Tup M l) ℂ) ∈ unitaryGroup (Tup M l) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  by_cases hm : (Fintype.card (Tup M l) : ℝ) = 1
  · have : (genMat : Matrix (Tup M l) (Tup M l) ℂ) = 1 := by
      ext x y
      simp only [genMat, Matrix.of_apply, hm, if_true, Matrix.one_apply]
    rw [this, star_one, Matrix.mul_one]
  · ext x z
    simp only [Matrix.mul_apply, Matrix.star_apply, genMat, Matrix.of_apply, hm, if_false,
      Matrix.one_apply]
    have key := genMat_real hm x z
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [← Complex.ofReal_sum, key]
    split_ifs <;> simp

/-- The reordering of the full system putting the challenge register `S` first. -/
def eS {Wk Dr : Type} :
    Sys8 Wk Dr M l ≃ Tup M l × (Wk × (OutReg M l 1 × (Dr × Fin (2 ^ 1)))) where
  toFun i := (i.2.2.2.1, (i.1, (i.2.1, (i.2.2.1, i.2.2.2.2))))
  invFun a := (a.2.1, (a.2.2.1, (a.2.2.2.1, (a.1, a.2.2.2.2))))
  left_inv _ := rfl
  right_inv _ := rfl

lemma genSys_mem [NeZero M] {Wk Dr : Type} [Fintype Wk] [DecidableEq Wk] [Fintype Dr]
    [DecidableEq Dr] :
    (genSys : Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ) ∈ unitaryGroup (Sys8 Wk Dr M l) ℂ := by
  have heq : (genSys : Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ) =
      (Matrix.of fun (a b : Tup M l × (Wk × (OutReg M l 1 × (Dr × Fin (2 ^ 1))))) =>
        if a.2 = b.2 then (genMat : Matrix (Tup M l) (Tup M l) ℂ) a.1 b.1 else 0).submatrix
        eS eS := by
    ext i j
    simp only [genSys, Matrix.submatrix_apply, Matrix.of_apply, eS, Equiv.coe_fn_mk,
      Prod.mk.injEq]
  rw [heq]
  exact submatrix_mem _ (kron_one_mem _ genMat_mem) _

end steps

section proj
variable {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ} [NeZero M]

lemma diag01_idem {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → Prop) [DecidablePred p] :
    (diagonal fun i => if p i then (1 : ℂ) else 0) * (diagonal fun i => if p i then (1 : ℂ) else 0) =
      diagonal fun i => if p i then (1 : ℂ) else 0 := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext i; split_ifs <;> simp

lemma diag01_herm {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → Prop) [DecidablePred p] :
    (diagonal fun i => if p i then (1 : ℂ) else 0).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1; funext i; simp only [Pi.star_apply]; split_ifs <;> simp

lemma piReset_eq {Wk Dr : Type} [Fintype Wk] [DecidableEq Wk] [Fintype Dr] [DecidableEq Dr] :
    (piReset : Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ) =
      diagonal fun i => if i.2.2.2.1 = tup0 ∧ i.2.2.2.2.val = 0 then (1 : ℂ) else 0 := by
  unfold piReset
  congr
  exact Subsingleton.elim _ _

lemma piReset_idem {Wk Dr : Type} [Fintype Wk] [DecidableEq Wk] [Fintype Dr] [DecidableEq Dr] :
    (piReset : Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ) * piReset = piReset := by
  rw [piReset_eq, diag01_idem]

lemma piReset_herm {Wk Dr : Type} [Fintype Wk] [DecidableEq Wk] [Fintype Dr] [DecidableEq Dr] :
    (piReset : Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ).IsHermitian := by
  rw [piReset_eq]; exact diag01_herm _

lemma piStep5_eq {Wk : Type} [Fintype Wk] [DecidableEq Wk] (yH : DStd M n → Fin (2 ^ n)) :
    (piStep5 yH : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ) =
      diagonal fun i => if i.2.2.2.2.val = 1 ∧ IsValid i.2.2.2.1 ∧
        tupleSum i.2.2.1 i.2.2.2.1 = yH i.2.2.1 then (1 : ℂ) else 0 := by
  unfold piStep5
  congr
  exact Subsingleton.elim _ _

lemma piStep5_idem {Wk : Type} [Fintype Wk] [DecidableEq Wk] (yH : DStd M n → Fin (2 ^ n)) :
    (piStep5 yH : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ) * piStep5 yH =
      piStep5 yH := by
  rw [piStep5_eq, diag01_idem]

lemma piStep5_herm {Wk : Type} [Fintype Wk] [DecidableEq Wk] (yH : DStd M n → Fin (2 ^ n)) :
    (piStep5 yH : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ).IsHermitian := by
  rw [piStep5_eq]; exact diag01_herm _

/-- The unitary `V` with `Π_FlipTest = V† Π₅ V`. -/
noncomputable def Vmat (A' : AdvAlg Q M l n) :
    Matrix (Sys8 (Q × A'.A) (DStd M n) M l) (Sys8 (Q × A'.A) (DStd M n) M l) ℂ :=
  (storeMat)ᴴ * A'.op * storeMat * genSys

lemma Vmat_mem (A' : AdvAlg Q M l n) :
    Vmat A' ∈ unitaryGroup (Sys8 (Q × A'.A) (DStd M n) M l) ℂ := by
  unfold Vmat
  refine Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ ?_ (op_mem A'))
    storeMat_mem) genSys_mem
  rw [← Matrix.star_eq_conjTranspose]
  exact Unitary.star_mem storeMat_mem

lemma piFT_eq (A' : AdvAlg Q M l n) (yH : DStd M n → Fin (2 ^ n)) :
    piFT A' yH = star (Vmat A') * piStep5 yH * Vmat A' := by
  unfold piFT Vmat
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma piFT_idem (A' : AdvAlg Q M l n) (yH : DStd M n → Fin (2 ^ n)) :
    piFT A' yH * piFT A' yH = piFT A' yH := by
  have hV := Vmat_mem A'
  rw [Matrix.mem_unitaryGroup_iff] at hV
  rw [piFT_eq]
  calc star (Vmat A') * piStep5 yH * Vmat A' * (star (Vmat A') * piStep5 yH * Vmat A')
      = star (Vmat A') * piStep5 yH * (Vmat A' * star (Vmat A')) * piStep5 yH * Vmat A' := by
        simp only [Matrix.mul_assoc]
    _ = star (Vmat A') * (piStep5 yH * piStep5 yH) * Vmat A' := by
        rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = star (Vmat A') * piStep5 yH * Vmat A' := by rw [piStep5_idem]

lemma piFT_herm (A' : AdvAlg Q M l n) (yH : DStd M n → Fin (2 ^ n)) :
    (piFT A' yH).IsHermitian := by
  rw [piFT_eq, Matrix.IsHermitian, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (piStep5_herm yH).eq,
    Matrix.mul_assoc]

end proj

section algebra
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma powAB (A B : Matrix ι ι ℂ) (hA : A * A = A) (j : ℕ) :
    (A * B) ^ (j + 1) = (A * B * A) ^ j * (A * B) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc (A * B) ^ (j + 1 + 1) = (A * B) ^ (j + 1) * (A * B) := pow_succ _ _
      _ = (A * B * A) ^ j * (A * B) * (A * B) := by rw [ih]
      _ = (A * B * A) ^ j * (A * B * A) * (A * B) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc A A B, hA]
      _ = (A * B * A) ^ (j + 1) * (A * B) := by rw [pow_succ]

lemma powBA (A B : Matrix ι ι ℂ) (hA : A * A = A) (j : ℕ) :
    (B * A) ^ (j + 1) = (B * A) * (A * B * A) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hBA : (B * A) * (A * B * A) = (B * A) * (B * A) := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc A A, hA]
    calc (B * A) ^ (j + 1 + 1) = (B * A) * (B * A) ^ (j + 1) := pow_succ' _ _
      _ = (B * A) * ((B * A) * (A * B * A) ^ j) := by rw [ih]
      _ = ((B * A) * (B * A)) * (A * B * A) ^ j := by simp only [Matrix.mul_assoc]
      _ = ((B * A) * (A * B * A)) * (A * B * A) ^ j := by rw [hBA]
      _ = (B * A) * (A * B * A) ^ (j + 1) := by rw [pow_succ' (A * B * A) j, Matrix.mul_assoc]

lemma powABBA (A B : Matrix ι ι ℂ) (hA : A * A = A) (hB : B * B = B) (j : ℕ) :
    (A * B) ^ (j + 1) * (B * A) ^ (j + 1) = (A * B * A) ^ (2 * j + 1) := by
  rw [powAB A B hA, powBA A B hA]
  have hmid : (A * B) * (B * A) = A * B * A := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B B A, hB, Matrix.mul_assoc]
  calc (A * B * A) ^ j * (A * B) * ((B * A) * (A * B * A) ^ j)
      = (A * B * A) ^ j * ((A * B) * (B * A)) * (A * B * A) ^ j := by
        simp only [Matrix.mul_assoc]
    _ = (A * B * A) ^ j * (A * B * A) * (A * B * A) ^ j := by rw [hmid]
    _ = (A * B * A) ^ (2 * j + 1) := by
        rw [← pow_succ, ← pow_add]; congr 1; ring

lemma trace_spectral (ρ M : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hM : M.PosSemidef) :
    ∃ (w μ : ι → ℝ), (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ μ i) ∧
      ∀ p : ℕ, (ρ * M ^ p).trace.re = ∑ i, w i * μ i ^ p := by
  have hMH := hM.1
  set U : Matrix ι ι ℂ := (hMH.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hMH.eigenvectorUnitary
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self hMH.eigenvectorUnitary
  have hspec := hMH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set μ := hMH.eigenvalues with hμ_def
  have hμ : ∀ i, 0 ≤ μ i := hM.eigenvalues_nonneg
  have hpow : ∀ p : ℕ, M ^ p = U * diagonal (fun i => ((μ i : ℂ)) ^ p) * star U := by
    intro p
    induction p with
    | zero => simp [hUU']
    | succ p ih =>
      rw [pow_succ, ih]
      conv_lhs => rw [hspec]
      calc U * diagonal (fun i => ((μ i : ℂ)) ^ p) * star U *
            (U * diagonal (RCLike.ofReal ∘ hMH.eigenvalues) * star U)
          = U * (diagonal (fun i => ((μ i : ℂ)) ^ p) * (star U * U) *
              diagonal (RCLike.ofReal ∘ hMH.eigenvalues)) * star U := by
            simp only [Matrix.mul_assoc]
        _ = U * diagonal (fun i => ((μ i : ℂ)) ^ (p + 1)) * star U := by
            rw [hUU, Matrix.mul_one, diagonal_mul_diagonal]
            congr 2
  set X : Matrix ι ι ℂ := star U * ρ * U with hX
  have hXpsd : X.PosSemidef := by
    rw [hX, Matrix.star_eq_conjTranspose]
    exact hρ.conjTranspose_mul_mul_same U
  refine ⟨fun i => (X i i).re, μ, fun i => ?_, hμ, fun p => ?_⟩
  · have := hXpsd.diag_nonneg (i := i)
    exact (Complex.nonneg_iff.mp this).1
  · rw [hpow p]
    have htr : (ρ * (U * diagonal (fun i => ((μ i : ℂ)) ^ p) * star U)).trace =
        (X * diagonal (fun i => ((μ i : ℂ)) ^ p)).trace := by
      rw [hX, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [htr, Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_diagonal, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]

lemma cs_pow (w μ : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hμ : ∀ i, 0 ≤ μ i) (j : ℕ) :
    (∑ i, w i * μ i ^ (2 * j + 3)) ^ 2 ≤
      (∑ i, w i * μ i ^ (2 * j + 1)) * (∑ i, w i * μ i ^ (2 * j + 5)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => Real.sqrt (w i) * μ i ^ j * Real.sqrt (μ i))
    (fun i => Real.sqrt (w i) * μ i ^ (j + 2) * Real.sqrt (μ i))
  have e1 : ∀ i, Real.sqrt (w i) * μ i ^ j * Real.sqrt (μ i) *
      (Real.sqrt (w i) * μ i ^ (j + 2) * Real.sqrt (μ i)) = w i * μ i ^ (2 * j + 3) := by
    intro i
    have h1 := Real.mul_self_sqrt (hw i)
    have h2 := Real.mul_self_sqrt (hμ i)
    calc Real.sqrt (w i) * μ i ^ j * Real.sqrt (μ i) *
          (Real.sqrt (w i) * μ i ^ (j + 2) * Real.sqrt (μ i))
        = (Real.sqrt (w i) * Real.sqrt (w i)) * (Real.sqrt (μ i) * Real.sqrt (μ i)) *
            μ i ^ (2 * j + 2) := by ring
      _ = w i * μ i ^ (2 * j + 3) := by rw [h1, h2]; ring
  have e2 : ∀ i, (Real.sqrt (w i) * μ i ^ j * Real.sqrt (μ i)) ^ 2 = w i * μ i ^ (2 * j + 1) := by
    intro i
    rw [mul_pow, mul_pow, Real.sq_sqrt (hw i), Real.sq_sqrt (hμ i)]; ring
  have e3 : ∀ i, (Real.sqrt (w i) * μ i ^ (j + 2) * Real.sqrt (μ i)) ^ 2 =
      w i * μ i ^ (2 * j + 5) := by
    intro i
    rw [mul_pow, mul_pow, Real.sq_sqrt (hw i), Real.sq_sqrt (hμ i)]; ring
  simp only [e1, e2, e3] at hcs
  exact hcs

lemma ratio_of_logconvex (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : b ^ 2 ≤ a * c) : b / a ≤ c / b := by
  rcases eq_or_lt_of_le hb with hb0 | hbpos
  · rw [← hb0, zero_div, div_zero]
  · have hapos : 0 < a := by
      rcases eq_or_lt_of_le ha with ha0 | hapos
      · rw [← ha0, zero_mul] at h; nlinarith
      · exact hapos
    rw [div_le_div_iff₀ hapos hbpos]
    nlinarith

end algebra

section rho
variable {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ} [NeZero M]

lemma rhoStd_psd (A' : AdvAlg Q M l n) : (rhoStd A').PosSemidef := by
  classical
  let good : Sys8 (Q × A'.A) (DStd M n) M l → Prop := fun i =>
    i.1.2 = A'.a0 ∧ (∀ t, (i.2.1 t).val = 0) ∧ i.2.2.2.1 = tup0 ∧ i.2.2.2.2.val = 0
  let v : Q → Sys8 (Q × A'.A) (DStd M n) M l → ℂ := fun q i => if i.1.1 = q ∧ good i then 1 else 0
  set c : ℝ := ((Fintype.card Q : ℝ) * Fintype.card (DStd M n))⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have h : rhoStd A' = ∑ q, c • vecMulVec (v q) (star (v q)) := by
    ext i j
    simp only [rhoStd, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
      Pi.star_apply]
    by_cases hij : i.1.1 = j.1.1 ∧ good i ∧ good j
    · obtain ⟨h1, hi, hj⟩ := hij
      rw [if_pos ⟨h1, hi.1, hj.1, hi.2.1, hj.2.1, hi.2.2.1, hj.2.2.1, hi.2.2.2, hj.2.2.2⟩]
      rw [Finset.sum_eq_single i.1.1]
      · have hv1 : v i.1.1 i = 1 := by simp [v, hi]
        have hv2 : v i.1.1 j = 1 := by simp [v, hj, h1]
        rw [hv1, hv2, star_one, mul_one, Complex.real_smul, mul_one, hc]
      · intro q _ hq
        simp [v, Ne.symm hq]
      · simp
    · rw [if_neg]
      · symm
        apply Finset.sum_eq_zero
        intro q _
        simp only [v]
        by_cases hq1 : i.1.1 = q ∧ good i
        · by_cases hq2 : j.1.1 = q ∧ good j
          · exfalso; exact hij ⟨hq1.1.trans hq2.1.symm, hq1.2, hq2.2⟩
          · simp [hq2]
        · simp [hq1]
      · rintro ⟨h1, hi1, hj1, hi2, hj2, hi3, hj3, hi4, hj4⟩
        exact hij ⟨h1, ⟨hi1, hi2, hi3, hi4⟩, ⟨hj1, hj2, hj3, hj4⟩⟩
  rw [h]
  apply Matrix.posSemidef_sum
  intro q _
  exact (Matrix.posSemidef_vecMulVec_self_star _).smul hc0

end rho

end N84

namespace N82

open Matrix N84

section vec
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma trace_vecMulVec_mul (a b : ι → ℂ) (N : Matrix ι ι ℂ) :
    (vecMulVec a b * N).trace = b ⬝ᵥ (N *ᵥ a) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _
  ring

lemma sumNormSq_eq_trace (Y : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    ∑ i, Complex.normSq ((Y *ᵥ ψ) i) = (Matrix.trace (vecMulVec ψ (star ψ) * (Yᴴ * Y))).re := by
  rw [trace_vecMulVec_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]

end vec

section hadamard
variable {M l : ℕ}

lemma fin21_cases (b : Fin (2 ^ 1)) : b.val = 0 ∨ b.val = 1 := by
  have := b.isLt; norm_num at this; omega

lemma card_outReg : (Fintype.card (OutReg M l 1) : ℝ) = 2 ^ Fintype.card (Tup M l) := by
  simp [OutReg]

lemma hadamard_orth (r r' : OutReg M l 1) :
    ∑ q : OutReg M l 1, hadAmp r q * star (hadAmp r' q) = if r = r' then 1 else 0 := by
  set c : ℝ := (Real.sqrt (Fintype.card (OutReg M l 1) : ℝ))⁻¹ with hc
  have hc2 : c * c = ((2 : ℝ) ^ Fintype.card (Tup M l))⁻¹ := by
    rw [hc, ← mul_inv, Real.mul_self_sqrt (by positivity), card_outReg]
  have hterm : ∀ q : OutReg M l 1, hadAmp r q * star (hadAmp r' q) =
      ((c * c : ℝ) : ℂ) * ∏ t, (-1 : ℂ) ^ ((r t).val * (q t).val + (r' t).val * (q t).val) := by
    intro q
    simp only [hadAmp, ← hc, star_mul', star_pow, star_neg, star_one, Complex.star_def,
      Complex.conj_ofReal]
    rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, pow_add]
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun q _ => hterm q), ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun t (b : Fin (2 ^ 1)) =>
    (-1 : ℂ) ^ ((r t).val * b.val + (r' t).val * b.val))]
  have hfac : ∀ t : Tup M l, ∑ b : Fin (2 ^ 1), (-1 : ℂ) ^ ((r t).val * b.val + (r' t).val * b.val) =
      if r t = r' t then 2 else 0 := by
    intro t
    have hsum : ∑ b : Fin (2 ^ 1), (-1 : ℂ) ^ ((r t).val * b.val + (r' t).val * b.val) =
        1 + (-1 : ℂ) ^ ((r t).val + (r' t).val) := by
      rw [show (Finset.univ : Finset (Fin (2 ^ 1))) = {0, 1} by decide]
      rw [Finset.sum_pair (by decide)]
      simp
    rw [hsum]
    rcases fin21_cases (r t) with h1 | h1 <;> rcases fin21_cases (r' t) with h2 | h2
    · rw [h1, h2, if_pos (Fin.ext (h1.trans h2.symm))]; norm_num
    · rw [h1, h2, if_neg (fun h => by rw [Fin.ext_iff, h1, h2] at h; exact absurd h (by norm_num))]
      norm_num
    · rw [h1, h2, if_neg (fun h => by rw [Fin.ext_iff, h1, h2] at h; exact absurd h (by norm_num))]
      norm_num
    · rw [h1, h2, if_pos (Fin.ext (h1.trans h2.symm))]; norm_num
  rw [Finset.prod_congr rfl (fun t _ => hfac t)]
  by_cases hrr : r = r'
  · rw [if_pos hrr]
    have : ∀ t, r t = r' t := fun t => by rw [hrr]
    simp only [this, if_true, Finset.prod_const, Finset.card_univ]
    rw [hc2]; push_cast
    field_simp
  · rw [if_neg hrr]
    have : ∃ t, r t ≠ r' t := by
      by_contra h; push_neg at h; exact hrr (funext h)
    obtain ⟨t, ht⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ t) (by rw [if_neg ht]), mul_zero]

lemma parseval (a : OutReg M l 1 → ℂ) :
    ∑ q : OutReg M l 1, Complex.normSq (∑ r, a r * hadAmp r q) = ∑ r, Complex.normSq (a r) := by
  have h1 : ∀ q : OutReg M l 1, (Complex.normSq (∑ r, a r * hadAmp r q) : ℂ) =
      ∑ r, ∑ r', a r * star (a r') * (hadAmp r q * star (hadAmp r' q)) := by
    intro q
    rw [← Complex.mul_conj, ← Complex.star_def, star_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro r' _
    rw [star_mul']; ring
  apply Complex.ofReal_injective
  push_cast
  rw [Finset.sum_congr rfl (fun q _ => h1 q), Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r _
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hadamard_orth]
  rw [Finset.sum_eq_single r]
  · simp [Complex.mul_conj]
  · intro r' _ hr'; simp [Ne.symm hr']
  · simp

end hadamard

section advice
variable {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ} [NeZero M]

lemma adviceVec_norm (A' : AdvAlg Q M l n) (adv : DStd M n → OutReg M l 1 → Q → ℂ)
    (hadv : IsAdvice adv) : ∑ i, Complex.normSq (adviceVec A' adv i) = 1 := by
  classical
  set c : ℝ := (Real.sqrt ((Fintype.card (DStd M n) : ℝ) * Fintype.card (OutReg M l 1)))⁻¹
    with hc
  have hc2 : c ^ 2 = ((Fintype.card (DStd M n) : ℝ) * Fintype.card (OutReg M l 1))⁻¹ := by
    rw [hc, inv_pow, Real.sq_sqrt (by positivity)]
  let P : Sys8 (Q × A'.A) (DStd M n) M l → Prop := fun i =>
    i.1.2 = A'.a0 ∧ i.2.2.2.1 = tup0 ∧ i.2.2.2.2.val = 0
  let F : Q × OutReg M l 1 × DStd M n → ℝ := fun x =>
    c ^ 2 * Complex.normSq (∑ r, adv x.2.2 r x.1 * hadAmp r x.2.1)
  have h1 : ∀ i, Complex.normSq (adviceVec A' adv i) =
      if P i then F (i.1.1, i.2.1, i.2.2.1) else 0 := by
    intro i
    simp only [adviceVec, P, F]
    split_ifs
    · rw [Complex.normSq_mul, Complex.normSq_ofReal, ← hc, sq]
    · simp
  rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.sum_filter]
  have hb0 : (0 : ℕ) < 2 ^ 1 := by norm_num
  rw [Finset.sum_nbij' (fun i => (i.1.1, i.2.1, i.2.2.1))
    (fun x => ((x.1, A'.a0), (x.2.1, (x.2.2, (tup0, ⟨0, hb0⟩)))))
    (t := Finset.univ) (g := F)]
  · -- the sum over `Q × R × D`
    simp only [F, ← Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    have h2 : ∀ q : Q, ∑ rh : OutReg M l 1, ∑ H : DStd M n,
        Complex.normSq (∑ r, adv H r q * hadAmp r rh) = ∑ H : DStd M n, ∑ r, Complex.normSq (adv H r q) := by
      intro q
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro H _
      exact parseval (fun r => adv H r q)
    rw [Finset.sum_congr rfl (fun q _ => h2 q), Finset.sum_comm]
    have h3 : ∀ H : DStd M n, ∑ q : Q, ∑ r, Complex.normSq (adv H r q) = Fintype.card (OutReg M l 1) := by
      intro H
      rw [Finset.sum_comm]
      have : ∀ r, ∑ q : Q, Complex.normSq (adv H r q) = 1 := fun r => hadv H r
      rw [Finset.sum_congr rfl (fun r _ => this r)]
      simp
    rw [Finset.sum_congr rfl (fun H _ => h3 H), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hc2]
    have hD : (0 : ℝ) < Fintype.card (DStd M n) := by exact_mod_cast Fintype.card_pos
    have hR : (0 : ℝ) < Fintype.card (OutReg M l 1) := by exact_mod_cast Fintype.card_pos
    field_simp
  · intro i _; simp
  · intro x _
    simp [P]
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hi
    obtain ⟨h1, h2, h3⟩ := hi
    obtain ⟨⟨q, a⟩, rh, H, s, b⟩ := i
    simp only at h1 h2 h3 ⊢
    have hb : b = ⟨0, hb0⟩ := Fin.ext h3
    rw [h1, h2, hb]
  · intro x _; rfl
  · intro i _; rfl

end advice

end N82

open N84 N82 Matrix

theorem l82 {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ} [NeZero M] (A' : AdvAlg Q M l n)
    (yH : DStd M n → Fin (2 ^ n)) (adv : DStd M n → OutReg M l 1 → Q → ℂ) (hadv : IsAdvice adv)
    (k : ℕ) (hk : 1 ≤ k) :
    pFlip A' yH adv 1 ≤ (pFlip A' yH adv k) ^ ((1 : ℝ) / (2 * (k : ℝ) - 1)) := by
  set B := piFT A' yH with hB
  set A := (piReset : Matrix (Sys8 (Q × A'.A) (DStd M n) M l) (Sys8 (Q × A'.A) (DStd M n) M l) ℂ)
    with hA
  have hAA : A * A = A := piReset_idem
  have hBB : B * B = B := piFT_idem A' yH
  have hAH : A.IsHermitian := piReset_herm
  have hBH : B.IsHermitian := piFT_herm A' yH
  have hMpsd : (A * B * A).PosSemidef := by
    have : A * B * A = (B * A)ᴴ * (B * A) := by
      rw [Matrix.conjTranspose_mul, hAH.eq, hBH.eq]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc B B A, hBB]
    rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self _
  set ψ := adviceVec A' adv with hψ
  have hρ : (vecMulVec ψ (star ψ)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star ψ
  obtain ⟨w, μ, hw, hμ, htr⟩ := trace_spectral (vecMulVec ψ (star ψ)) (A * B * A) hρ hMpsd
  have hP : ∀ j : ℕ, pFlip A' yH adv (j + 1) = ∑ i, w i * μ i ^ (2 * j + 1) := by
    intro j
    unfold pFlip
    rw [sumNormSq_eq_trace, Matrix.conjTranspose_pow, Matrix.conjTranspose_mul, hAH.eq, hBH.eq,
      powABBA A B hAA hBB j]
    exact htr _
  have hW : ∑ i, w i = 1 := by
    have h0 := htr 0
    simp only [pow_zero, mul_one] at h0
    have h1 := sumNormSq_eq_trace (1 : Matrix (Sys8 (Q × A'.A) (DStd M n) M l)
      (Sys8 (Q × A'.A) (DStd M n) M l) ℂ) ψ
    rw [Matrix.one_mulVec, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_one] at h1
    rw [← h0, ← h1]
    exact adviceVec_norm A' adv hadv
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 : pFlip A' yH adv 1 = ∑ i, w i * μ i := by
    have := hP 0; simpa using this
  rw [h1, hP j]
  have hjen := Real.pow_arith_mean_le_arith_mean_pow Finset.univ w μ (fun i _ => hw i) hW
    (fun i _ => hμ i) (2 * j + 1)
  have hexp : (1 : ℝ) / (2 * ((j + 1 : ℕ) : ℝ) - 1) = (((2 * j + 1 : ℕ) : ℝ))⁻¹ := by
    rw [one_div]; congr 1; push_cast; ring
  rw [hexp]
  have hnn : 0 ≤ ∑ i, w i * μ i := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hμ i))
  calc ∑ i, w i * μ i = ((∑ i, w i * μ i) ^ (2 * j + 1)) ^ (((2 * j + 1 : ℕ) : ℝ))⁻¹ :=
        (Real.pow_rpow_inv_natCast hnn (by omega)).symm
    _ ≤ (∑ i, w i * μ i ^ (2 * j + 1)) ^ (((2 * j + 1 : ℕ) : ℝ))⁻¹ :=
        Real.rpow_le_rpow (pow_nonneg hnn _) hjen (by positivity)

namespace N83

open Matrix N84

section nsq
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The squared norm of a vector. -/
noncomputable def nsq (v : ι → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

lemma nsq_nonneg (v : ι → ℂ) : 0 ≤ nsq v := Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)

lemma nsq_eq_dot (v : ι → ℂ) : (nsq v : ℂ) = star v ⬝ᵥ v := by
  unfold nsq
  push_cast
  simp only [dotProduct, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.normSq_eq_conj_mul_self]; rfl

lemma nsq_mulVec_eq (U : Matrix ι ι ℂ) (v : ι → ℂ) :
    (nsq (U *ᵥ v) : ℂ) = star v ⬝ᵥ ((Uᴴ * U) *ᵥ v) := by
  rw [nsq_eq_dot, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

lemma nsq_unitary (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) :
    nsq (U *ᵥ v) = nsq v := by
  apply Complex.ofReal_injective
  rw [nsq_mulVec_eq, nsq_eq_dot]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU
  rw [hU, Matrix.one_mulVec]

lemma nsq_proj_split (P : Matrix ι ι ℂ) (hH : P.IsHermitian) (hI : P * P = P) (v : ι → ℂ) :
    nsq (P *ᵥ v) + nsq ((1 - P) *ᵥ v) = nsq v := by
  apply Complex.ofReal_injective
  push_cast
  rw [nsq_mulVec_eq, nsq_mulVec_eq, nsq_eq_dot, ← dotProduct_add, ← Matrix.add_mulVec]
  have hM : Pᴴ * P + (1 - P)ᴴ * (1 - P) = 1 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH.eq]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hI]
    abel
  rw [hM, Matrix.one_mulVec]

lemma nsq_proj_le (P : Matrix ι ι ℂ) (hH : P.IsHermitian) (hI : P * P = P) (v : ι → ℂ) :
    nsq (P *ᵥ v) ≤ nsq v := by
  have := nsq_proj_split P hH hI v
  have := nsq_nonneg ((1 - P) *ᵥ v)
  linarith

lemma nsq_add_le (u v : ι → ℂ) : nsq (u + v) ≤ 2 * nsq u + 2 * nsq v := by
  unfold nsq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Pi.add_apply]
  have h1 := Complex.normSq_add (u i) (v i)
  have h2 : 0 ≤ Complex.normSq (u i - v i) := Complex.normSq_nonneg _
  rw [Complex.normSq_sub] at h2
  linarith

lemma nsq_sub_le (u v : ι → ℂ) : nsq (u - v) ≤ 2 * nsq u + 2 * nsq v := by
  have := nsq_add_le u (-v)
  have hn : nsq (-v) = nsq v := by unfold nsq; simp [Complex.normSq_neg]
  rw [sub_eq_add_neg]; linarith

lemma nsq_diag01 (f : ι → Prop) [DecidablePred f] (v : ι → ℂ) :
    nsq (Matrix.diagonal (fun i => if f i then (1 : ℂ) else 0) *ᵥ v) =
      ∑ i, if f i then Complex.normSq (v i) else 0 := by
  unfold nsq
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_diagonal]
  split_ifs <;> simp

lemma perm_apply (σ : ι ≃ ι) (v : ι → ℂ) (i : ι) : (permMat σ *ᵥ v) i = v (σ.symm i) := by
  simp only [mulVec, dotProduct, permMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp
  · intro j _ hj
    rw [if_neg]
    intro h; apply hj; rw [h, Equiv.symm_apply_apply]
  · simp

lemma nsq_perm (σ : ι ≃ ι) (v : ι → ℂ) : nsq (permMat σ *ᵥ v) = nsq v := by
  unfold nsq
  simp only [perm_apply]
  exact Equiv.sum_comp σ.symm (fun i => Complex.normSq (v i))

/-- Pythagoras for vectors with disjoint supports indexed by a function `key`. -/
lemma nsq_sum_disjoint {κ : Type*} [Fintype κ] (key : ι → κ) (u : κ → ι → ℂ)
    (hu : ∀ s i, key i ≠ s → u s i = 0) :
    nsq (∑ s, u s) = ∑ s, nsq (u s) := by
  unfold nsq
  have h1 : ∀ i, (∑ s, u s) i = u (key i) i := by
    intro i
    rw [Finset.sum_apply, Finset.sum_eq_single (key i)]
    · intro s _ hs; exact hu s i (Ne.symm hs)
    · simp
  simp only [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (key i)]
  · intro s _ hs; rw [hu s i (Ne.symm hs), map_zero]
  · simp

lemma diag_comm_perm (d : ι → ℂ) (σ : ι ≃ ι) (hd : ∀ j, d (σ j) = d j) :
    Matrix.diagonal d * permMat σ = permMat σ * Matrix.diagonal d := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, permMat, Matrix.of_apply, ite_mul, mul_ite,
    zero_mul, mul_zero, one_mul, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  by_cases h : i = σ j
  · rw [if_pos h, if_pos h, h, hd]
  · rw [if_neg h, if_neg h]

lemma perm_comm_perm (σ τ : ι ≃ ι) (h : ∀ j, σ (τ j) = τ (σ j)) :
    permMat σ * permMat τ = permMat τ * permMat σ := by
  ext i j
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single (τ j), Finset.sum_eq_single (σ j)]
  · simp only [if_true, h]
  · intro l _ hl; simp [hl]
  · simp
  · intro l _ hl; simp [hl]
  · simp

lemma diag_comm_diag (d e : ι → ℂ) :
    Matrix.diagonal d * Matrix.diagonal e = Matrix.diagonal e * Matrix.diagonal d := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext i; ring

end nsq

section ops
variable {Wk : Type} [Fintype Wk] [DecidableEq Wk] {M l n : ℕ}

/-- An operator on the working register, tensored with the identity. -/
def Lw {Dr : Type} [DecidableEq Dr] (U : Matrix Wk Wk ℂ) :
    Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ :=
  Matrix.of fun i j => if i.2 = j.2 then U i.1 j.1 else 0

lemma mul_perm_apply {Dr : Type} [Fintype Dr] [DecidableEq Dr]
    (A : Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ) (σ : Sys8 Wk Dr M l ≃ Sys8 Wk Dr M l)
    (i j : Sys8 Wk Dr M l) : (A * permMat σ) i j = A i (σ j) := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma perm_mul_apply {Dr : Type} [Fintype Dr] [DecidableEq Dr]
    (A : Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ) (σ : Sys8 Wk Dr M l ≃ Sys8 Wk Dr M l)
    (i j : Sys8 Wk Dr M l) : (permMat σ * A) i j = A (σ.symm i) j := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp
  · intro l _ hl
    rw [if_neg]
    intro h; apply hl; rw [h, Equiv.symm_apply_apply]
  · simp

lemma Lw_comm_perm {Dr : Type} [Fintype Dr] [DecidableEq Dr] (U : Matrix Wk Wk ℂ)
    (τ : (OutReg M l 1 × (Dr × (Tup M l × Fin (2 ^ 1)))) ≃ (OutReg M l 1 × (Dr × (Tup M l × Fin (2 ^ 1))))) :
    Lw (M := M) (l := l) (Dr := Dr) U * permMat (Equiv.prodCongr (Equiv.refl Wk) τ) =
      permMat (Equiv.prodCongr (Equiv.refl Wk) τ) * Lw U := by
  ext i j
  rw [mul_perm_apply, perm_mul_apply]
  simp only [Lw, Matrix.of_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id,
    Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.symm_apply_eq]

lemma Lw_comm_diag {Dr : Type} [Fintype Dr] [DecidableEq Dr] (U : Matrix Wk Wk ℂ)
    (d : (OutReg M l 1 × (Dr × (Tup M l × Fin (2 ^ 1)))) → ℂ) :
    Lw (M := M) (l := l) (Dr := Dr) U * Matrix.diagonal (fun i => d i.2) =
      Matrix.diagonal (fun i => d i.2) * Lw U := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Lw, Matrix.of_apply]
  split_ifs with h
  · rw [h]; ring
  · simp

/-- An operator acting on the `S ⊗ B` registers through a bijection. -/
def permSB {Dr : Type} (τ : (Tup M l × Fin (2 ^ 1)) ≃ (Tup M l × Fin (2 ^ 1))) :
    Sys8 Wk Dr M l ≃ Sys8 Wk Dr M l :=
  Equiv.prodCongr (Equiv.refl Wk) (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) τ))

lemma outEquivSys_permSB {Dr : Type} (p : Port Wk (Tup M l) (Fin (2 ^ 1)))
    (τ : (Tup M l × Fin (2 ^ 1)) ≃ (Tup M l × Fin (2 ^ 1))) (j : Sys8 Wk Dr M l) :
    outEquivSys p (permSB τ j) = permSB τ (outEquivSys p j) := rfl

variable {n : ℕ}

lemma step_comm_permSB (st : AStep Wk M l n) (τ : (Tup M l × Fin (2 ^ 1)) ≃ (Tup M l × Fin (2 ^ 1))) :
    st.matStd * permMat (permSB (Dr := DStd M n) τ) = permMat (permSB (Dr := DStd M n) τ) * st.matStd := by
  cases st with
  | unitary U hU => exact Lw_comm_perm U _
  | qH p =>
    apply diag_comm_perm
    intro j
    rfl
  | out p =>
    apply perm_comm_perm
    intro j
    exact (outEquivSys_permSB p τ j).symm

lemma step_comm_diag (st : AStep Wk M l n)
    (d : (DStd M n × (Tup M l × Fin (2 ^ 1))) → ℂ) :
    st.matStd * Matrix.diagonal (fun i : Sys8 Wk (DStd M n) M l => d i.2.2) =
      Matrix.diagonal (fun i : Sys8 Wk (DStd M n) M l => d i.2.2) * st.matStd := by
  cases st with
  | unitary U hU => exact Lw_comm_diag U (fun r => d r.2)
  | qH p => exact diag_comm_diag _ _
  | out p =>
    symm
    apply diag_comm_perm
    intro j
    rfl

lemma op_comm {Q : Type} [Fintype Q] [DecidableEq Q] (A' : AdvAlg Q M l n) (X : Matrix (Sys8 (Q × A'.A) (DStd M n) M l)
    (Sys8 (Q × A'.A) (DStd M n) M l) ℂ) (hX : ∀ st : AStep (Q × A'.A) M l n, st.matStd * X = X * st.matStd) :
    A'.op * X = X * A'.op := by
  have key : ∀ (L : List (AStep (Q × A'.A) M l n)) (acc : Matrix (Sys8 (Q × A'.A) (DStd M n) M l)
      (Sys8 (Q × A'.A) (DStd M n) M l) ℂ), acc * X = X * acc →
      (L.foldl (fun acc s => s.matStd * acc) acc) * X = X * (L.foldl (fun acc s => s.matStd * acc) acc) := by
    intro L
    induction L with
    | nil => intro acc h; simpa using h
    | cons st L ih =>
      intro acc h
      simp only [List.foldl_cons]
      apply ih
      rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, hX, Matrix.mul_assoc]
  exact key A'.steps 1 (by simp)

end ops

section core
variable {Wk : Type} [Fintype Wk] [DecidableEq Wk] {M l n : ℕ} [NeZero M]

lemma permMat_conjTranspose {ι : Type*} [DecidableEq ι] (σ : ι ≃ ι) :
    (permMat σ)ᴴ = permMat σ.symm := by
  ext i j
  simp only [Matrix.conjTranspose_apply, permMat, Matrix.of_apply]
  by_cases h : j = σ i
  · rw [if_pos h, if_pos (by rw [h, Equiv.symm_apply_apply])]; simp
  · rw [if_neg h, if_neg (by intro h2; apply h; rw [h2, Equiv.apply_symm_apply])]; simp

lemma storeEquiv_symm : (storeEquiv : Sys8 Wk (DStd M n) M l ≃ Sys8 Wk (DStd M n) M l).symm =
    storeEquiv := by
  ext i <;> rfl

lemma storeMat_conjTranspose :
    (storeMat : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ)ᴴ = storeMat := by
  unfold storeMat
  rw [permMat_conjTranspose, storeEquiv_symm]

lemma comm_vec {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (h : A * B = B * A) (v : ι → ℂ) :
    A *ᵥ (B *ᵥ v) = B *ᵥ (A *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec]

lemma bxor_bxor_cancel {k : ℕ} (u h : Fin (2 ^ k)) : bxor (bxor u h) h = u := by
  apply Fin.ext; simp [bxor, BitVec.xor_assoc]

lemma bxor_comm' {k : ℕ} (u h : Fin (2 ^ k)) : bxor u h = bxor h u := by
  apply Fin.ext; simp [bxor, Nat.xor_comm]

lemma bxor_assoc' {k : ℕ} (u h g : Fin (2 ^ k)) : bxor (bxor u h) g = bxor u (bxor h g) := by
  apply Fin.ext; simp [bxor, Nat.xor_assoc]

/-- Translation of the output register `R ↦ R ⊕ a`. -/
def xorR (a : OutReg M l 1) (R : OutReg M l 1) : OutReg M l 1 := fun t => bxor (R t) (a t)

lemma xorR_invol (a : OutReg M l 1) : Function.Involutive (xorR a) := by
  intro R; funext t; simp only [xorR, bxor_bxor_cancel]

/-- `R ↦ R ⊕ a` on the rest of the system. -/
def tauRest {Dr : Type} (a : OutReg M l 1) :
    (OutReg M l 1 × (Dr × (Tup M l × Fin (2 ^ 1)))) ≃ (OutReg M l 1 × (Dr × (Tup M l × Fin (2 ^ 1)))) :=
  Equiv.prodCongr (xorR_invol a).toPerm (Equiv.refl _)

/-- `R ↦ R ⊕ a` on the full system. -/
def tauR {Dr : Type} (a : OutReg M l 1) : Sys8 Wk Dr M l ≃ Sys8 Wk Dr M l :=
  Equiv.prodCongr (Equiv.refl Wk) (tauRest a)

lemma FaSB_invol (a : OutReg M l 1) :
    Function.Involutive (fun x : Tup M l × Fin (2 ^ 1) => (x.1, bxor x.2 (a x.1))) := by
  intro x; simp [bxor_bxor_cancel]

/-- `B ↦ B ⊕ a(S)`. -/
def FaSB (a : OutReg M l 1) : (Tup M l × Fin (2 ^ 1)) ≃ (Tup M l × Fin (2 ^ 1)) :=
  (FaSB_invol a).toPerm

lemma permMat_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (σ τ : ι ≃ ι) :
    permMat σ * permMat τ = permMat (τ.trans σ) := by
  ext i j
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Equiv.trans_apply]
  rw [Finset.sum_eq_single (τ j)]
  · simp only [if_true]
    split_ifs <;> simp_all
  · intro k _ hk; simp [hk]
  · simp

lemma permMat_one {ι : Type*} [Fintype ι] [DecidableEq ι] : permMat (Equiv.refl ι) = 1 := by
  ext i j
  simp only [permMat, Matrix.of_apply, Matrix.one_apply, Equiv.refl_apply]
  split_ifs <;> simp_all

variable {n : ℕ}

lemma step_tau (st : AStep Wk M l n) (a : OutReg M l 1) :
    st.matStd * permMat (tauR (Dr := DStd M n) a) = permMat (tauR (Dr := DStd M n) a) * st.matStd := by
  cases st with
  | unitary U hU => exact Lw_comm_perm U _
  | qH p =>
    apply diag_comm_perm
    intro j; rfl
  | out p =>
    apply perm_comm_perm
    intro j
    obtain ⟨w, R, rest⟩ := j
    show outEquivSys p (w, (xorR a R, rest)) = tauR a (outEquivSys p (w, (R, rest)))
    simp only [outEquivSys, Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply,
      Equiv.coe_refl, Prod.map, id, Equiv.prodAssoc_apply]
    simp only [writeEquiv, Equiv.coe_fn_mk]
    rcases h : p.e w with t | z
    · simp only [h]
      show (w, (Function.update (xorR a R) t.1 (bxor (xorR a R t.1) t.2.1), rest)) =
        (w, (xorR a (Function.update R t.1 (bxor (R t.1) t.2.1)), rest))
      congr 2
      funext y
      by_cases hy : y = t.1
      · rw [hy]
        simp only [Function.update_self, xorR]
        rw [bxor_assoc', bxor_comm' (a t.1), ← bxor_assoc']
      · simp only [Function.update_of_ne hy, xorR]
    · simp only [h]; rfl

lemma comm_left {ι : Type*} [Fintype ι] [DecidableEq ι] (A B X : Matrix ι ι ℂ) (h : A * B = B * A) :
    A * (B * X) = B * (A * X) := by
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]

lemma gen_tau (a : OutReg M l 1) :
    (genSys : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ) * permMat (tauR a) =
      permMat (tauR a) * genSys := by
  ext i j
  rw [mul_perm_apply, perm_mul_apply]
  have hs : (tauR (Wk := Wk) (Dr := DStd M n) a).symm i = tauR a i := by
    simp [tauR, tauRest, Function.Involutive.toPerm_symm]
  rw [hs]
  simp only [genSys, Matrix.of_apply, tauR, tauRest, Equiv.prodCongr_apply, Equiv.coe_refl,
    Prod.map, id, Function.Involutive.coe_toPerm]
  have hiff : i.2.1 = xorR a j.2.1 ↔ xorR a i.2.1 = j.2.1 := by
    constructor
    · intro h; rw [h, xorR_invol a]
    · intro h; rw [← h, xorR_invol a]
  by_cases hc : i.1 = j.1 ∧ xorR a i.2.1 = j.2.1 ∧ i.2.2.1 = j.2.2.1 ∧ i.2.2.2.2 = j.2.2.2.2
  · rw [if_pos ⟨hc.1, hiff.mpr hc.2.1, hc.2.2.1, hc.2.2.2⟩, if_pos hc]
  · rw [if_neg (fun h => hc ⟨h.1, hiff.mp h.2.1, h.2.2.1, h.2.2.2⟩), if_neg hc]

lemma store_tau (a : OutReg M l 1) :
    (storeMat : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ) * permMat (tauR a) =
      permMat (tauR a) * (permMat (permSB (FaSB a)) * storeMat) := by
  unfold storeMat
  rw [permMat_mul, permMat_mul, permMat_mul]
  congr 1
  apply Equiv.ext
  intro j
  obtain ⟨w, R, D, s, b⟩ := j
  show (w, (xorR a R, (D, (s, bxor b (xorR a R s))))) =
    (w, (xorR a R, (D, (s, bxor (bxor b (R s)) (a s)))))
  simp only [xorR, bxor_assoc']

lemma store_Fa (a : OutReg M l 1) :
    (storeMat : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ) *
      permMat (permSB (FaSB a)) = permMat (permSB (FaSB a)) * storeMat := by
  unfold storeMat
  rw [permMat_mul, permMat_mul]
  congr 1
  apply Equiv.ext
  intro j
  obtain ⟨w, R, D, s, b⟩ := j
  show (w, (R, (D, (s, bxor (bxor b (a s)) (R s))))) = (w, (R, (D, (s, bxor (bxor b (R s)) (a s)))))
  rw [bxor_assoc', bxor_comm' (a s), ← bxor_assoc']

lemma Fa_Fa (a : OutReg M l 1) :
    (permMat (permSB (Wk := Wk) (Dr := DStd M n) (FaSB a)) :
      Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ) *
      permMat (permSB (FaSB a)) = 1 := by
  rw [permMat_mul]
  have : (permSB (Wk := Wk) (Dr := DStd M n) (FaSB a)).trans (permSB (FaSB a)) = Equiv.refl _ := by
    apply Equiv.ext
    intro j
    obtain ⟨w, R, D, s, b⟩ := j
    show (w, (R, (D, (s, bxor (bxor b (a s)) (a s))))) = (w, (R, (D, (s, b))))
    rw [bxor_bxor_cancel]
  rw [this, permMat_one]

/-- The projector onto `D = H`. -/
noncomputable def PD (H : DStd M n) : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ :=
  Matrix.diagonal fun i => if i.2.2.1 = H then 1 else 0

lemma gen_PD (H : DStd M n) :
    (genSys : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ) * PD H = PD H * genSys := by
  ext i j
  simp only [PD, Matrix.mul_diagonal, Matrix.diagonal_mul, genSys, Matrix.of_apply]
  by_cases hc : i.1 = j.1 ∧ i.2.1 = j.2.1 ∧ i.2.2.1 = j.2.2.1 ∧ i.2.2.2.2 = j.2.2.2.2
  · rw [if_pos hc, hc.2.2.1]; ring
  · rw [if_neg hc]; ring

lemma store_PD (H : DStd M n) :
    (storeMat : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ) * PD H = PD H * storeMat := by
  symm
  exact diag_comm_perm _ _ (fun _ => rfl)

end core

section expt

lemma proj_eq {ι : Type*} (u : ι → ℂ) : proj u = vecMulVec u (star u) := by
  ext i j; rfl

lemma proj_conj {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (u : ι → ℂ) :
    A * proj u * Aᴴ = proj (A *ᵥ u) := by
  rw [proj_eq, proj_eq, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

lemma trace_proj_re {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    (Matrix.trace (proj u)).re = ∑ i, Complex.normSq (u i) := by
  simp only [Matrix.trace, Matrix.diag, proj, Matrix.of_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

lemma list_sum_map_fsum {β ι : Type*} [Fintype ι] (L : List β) (c : ι → ℝ) (g : β → ι → ℝ) :
    (L.map fun b => ∑ q, c q * g b q).sum = ∑ q, c q * (L.map fun b => g b q).sum := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib, mul_add]

lemma exptGo_lin {ι κ : Type} [Fintype ι] [Fintype κ] (R : List Outcome)
    (stages : List (List (Branch ι))) (c : κ → ℝ) (ρ : κ → Matrix ι ι ℂ) (labs : List Outcome) :
    exptGo R stages (∑ q, c q • ρ q) labs = ∑ q, c q * exptGo R stages (ρ q) labs := by
  induction stages generalizing ρ labs with
  | nil =>
    simp only [exptGo]
    split_ifs
    · rw [Matrix.trace_sum, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
    · simp
  | cons st rest ih =>
    simp only [exptGo]
    have h1 : ∀ b : Branch ι, b.op * (∑ q, c q • ρ q) * (b.op)ᴴ =
        ∑ q, c q • (b.op * ρ q * (b.op)ᴴ) := by
      intro b
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q _
      rw [Matrix.mul_smul, Matrix.smul_mul]
    simp only [h1, ih]
    exact list_sum_map_fsum st c _

end expt

section rho2
variable {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ} [NeZero M]

/-- The "initialized" registers: `A = a₀`, `R = 0`, `S = 0`, `B = 0`. -/
abbrev goodS (A' : AdvAlg Q M l n) {Dr : Type} (i : Sys8 (Q × A'.A) Dr M l) : Prop :=
  i.1.2 = A'.a0 ∧ (∀ t, (i.2.1 t).val = 0) ∧ i.2.2.2.1 = tup0 ∧ i.2.2.2.2.val = 0

/-- The pure components of `ρ_standard` (up to normalization). -/
noncomputable def vq (A' : AdvAlg Q M l n) (q : Q) : Sys8 (Q × A'.A) (DStd M n) M l → ℂ := by
  classical
  exact fun i => if i.1.1 = q ∧ goodS A' i then 1 else 0

/-- The normalization `(|Q| N^M)⁻¹`. -/
noncomputable def cR (Q : Type) [Fintype Q] (M n : ℕ) : ℝ :=
  ((Fintype.card Q : ℝ) * Fintype.card (DStd M n))⁻¹

lemma rhoStd_decomp (A' : AdvAlg Q M l n) :
    rhoStd A' = ∑ q, cR Q M n • proj (vq A' q) := by
  classical
  ext i j
  simp only [rhoStd, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, proj, vq]
  by_cases hij : i.1.1 = j.1.1 ∧ goodS A' i ∧ goodS A' j
  · obtain ⟨h1, hi, hj⟩ := hij
    rw [if_pos ⟨h1, hi.1, hj.1, hi.2.1, hj.2.1, hi.2.2.1, hj.2.2.1, hi.2.2.2, hj.2.2.2⟩]
    rw [Finset.sum_eq_single i.1.1]
    · rw [if_pos ⟨rfl, hi⟩, if_pos ⟨h1.symm, hj⟩]
      simp [cR, Complex.real_smul]
    · intro q _ hq
      simp [Ne.symm hq]
    · simp
  · rw [if_neg]
    · symm
      apply Finset.sum_eq_zero
      intro q _
      by_cases hq1 : i.1.1 = q ∧ goodS A' i
      · by_cases hq2 : j.1.1 = q ∧ goodS A' j
        · exfalso; exact hij ⟨hq1.1.trans hq2.1.symm, hq1.2, hq2.2⟩
        · simp [hq2]
      · simp [hq1]
    · rintro ⟨h1, hi1, hj1, hi2, hj2, hi3, hj3, hi4, hj4⟩
      exact hij ⟨h1, ⟨hi1, hi2, hi3, hi4⟩, ⟨hj1, hj2, hj3, hj4⟩⟩

end rho2

section main
variable {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ} [NeZero M] (A' : AdvAlg Q M l n)

lemma op_tau (a : OutReg M l 1) : A'.op * permMat (tauR a) = permMat (tauR a) * A'.op :=
  op_comm A' _ (fun st => step_tau st a)

lemma op_Fa (a : OutReg M l 1) :
    A'.op * permMat (permSB (FaSB a)) = permMat (permSB (FaSB a)) * A'.op :=
  op_comm A' _ (fun st => step_comm_permSB st (FaSB a))

lemma op_PD (H : DStd M n) : A'.op * PD H = PD H * A'.op :=
  op_comm A' _ (fun st => step_comm_diag st (fun r => if r.1 = H then 1 else 0))

lemma V_tau (a : OutReg M l 1) : Vmat A' * permMat (tauR a) = permMat (tauR a) * Vmat A' := by
  unfold Vmat
  rw [storeMat_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [gen_tau, ← Matrix.mul_assoc storeMat (permMat (tauR a)) genSys, store_tau]
  simp only [Matrix.mul_assoc]
  rw [comm_left _ _ _ (op_tau A' a), ← Matrix.mul_assoc storeMat (permMat (tauR a)), store_tau]
  simp only [Matrix.mul_assoc]
  rw [comm_left _ _ _ (op_Fa A' a), comm_left _ _ _ (store_Fa a),
    ← Matrix.mul_assoc (permMat (permSB (FaSB a))) (permMat (permSB (FaSB a))), Fa_Fa,
    Matrix.one_mul]

lemma V_PD (H : DStd M n) : Vmat A' * PD H = PD H * Vmat A' := by
  unfold Vmat
  rw [storeMat_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [gen_PD, comm_left _ _ _ (store_PD H), comm_left _ _ _ (op_PD A' H),
    comm_left _ _ _ (store_PD H)]

lemma piFT_comm (yH : DStd M n → Fin (2 ^ n))
    (X : Matrix (Sys8 (Q × A'.A) (DStd M n) M l) (Sys8 (Q × A'.A) (DStd M n) M l) ℂ)
    (hV : Vmat A' * X = X * Vmat A') (h5 : piStep5 yH * X = X * piStep5 yH) :
    piFT A' yH * X = X * piFT A' yH := by
  have hU := Vmat_mem A'
  have h1 : Vmat A' * star (Vmat A') = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have h2 : star (Vmat A') * Vmat A' = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hVs : star (Vmat A') * X = X * star (Vmat A') := by
    calc star (Vmat A') * X = star (Vmat A') * X * (Vmat A' * star (Vmat A')) := by
          rw [h1, Matrix.mul_one]
      _ = star (Vmat A') * (X * Vmat A') * star (Vmat A') := by simp only [Matrix.mul_assoc]
      _ = star (Vmat A') * (Vmat A' * X) * star (Vmat A') := by rw [hV]
      _ = (star (Vmat A') * Vmat A') * X * star (Vmat A') := by simp only [Matrix.mul_assoc]
      _ = X * star (Vmat A') := by rw [h2, Matrix.one_mul]
  rw [piFT_eq]
  simp only [Matrix.mul_assoc]
  rw [hV, ← Matrix.mul_assoc (piStep5 yH) X, h5, Matrix.mul_assoc, ← Matrix.mul_assoc (star (Vmat A')) X,
    hVs, Matrix.mul_assoc]

lemma Y_comm (yH : DStd M n → Fin (2 ^ n))
    (Z : Matrix (Sys8 (Q × A'.A) (DStd M n) M l) (Sys8 (Q × A'.A) (DStd M n) M l) ℂ)
    (hV : Vmat A' * Z = Z * Vmat A') (h5 : piStep5 yH * Z = Z * piStep5 yH)
    (hR : piReset * Z = Z * piReset) (S : ℕ) :
    (piFT A' yH * piReset) ^ S * Z = Z * (piFT A' yH * piReset) ^ S := by
  have h1 : Commute (piFT A' yH * piReset) Z := by
    show (piFT A' yH * piReset) * Z = Z * (piFT A' yH * piReset)
    rw [Matrix.mul_assoc, hR, ← Matrix.mul_assoc, piFT_comm A' yH Z hV h5, Matrix.mul_assoc]
  exact (h1.pow_left S).eq

lemma X_tau (yH : DStd M n → Fin (2 ^ n)) (a : OutReg M l 1) (S : ℕ) :
    (piFT A' yH * piReset) ^ S * permMat (tauR a) = permMat (tauR a) * (piFT A' yH * piReset) ^ S := by
  apply Y_comm A' yH _ (V_tau A' a)
  · rw [piStep5_eq]; exact diag_comm_perm _ _ (fun _ => rfl)
  · rw [piReset_eq]; exact diag_comm_perm _ _ (fun _ => rfl)

lemma X_PD (yH : DStd M n → Fin (2 ^ n)) (H : DStd M n) (S : ℕ) :
    (piFT A' yH * piReset) ^ S * PD H = PD H * (piFT A' yH * piReset) ^ S := by
  apply Y_comm A' yH _ (V_PD A' H)
  · rw [piStep5_eq]; exact diag_comm_diag _ _
  · rw [piReset_eq]; exact diag_comm_diag _ _

/-- The basis vectors `|q, a₀⟩ ⊗ |r̂⟩_R ⊗ |H⟩_D ⊗ |0⟩_S ⊗ |0⟩_B`. -/
noncomputable def ev (q : Q) (H : DStd M n) (r : OutReg M l 1) :
    Sys8 (Q × A'.A) (DStd M n) M l → ℂ := fun i =>
  if i.1 = (q, A'.a0) ∧ i.2.2.1 = H ∧ i.2.2.2.1 = tup0 ∧ i.2.2.2.2.val = 0 then hadAmp r i.2.1 else 0

/-- The character `a ↦ (-1)^{⟨r, a⟩}`. -/
noncomputable def chi (r a : OutReg M l 1) : ℂ := (-1 : ℂ) ^ (∑ t, (r t).val * (a t).val)

lemma neg_one_pow_mod2' (k : ℕ) : (-1 : ℂ) ^ k = (-1 : ℂ) ^ (k % 2) := by
  conv_lhs => rw [← Nat.div_add_mod k 2, pow_add, pow_mul]
  simp

lemma hadAmp_xor (r R a : OutReg M l 1) : hadAmp r (xorR a R) = chi r a * hadAmp r R := by
  unfold hadAmp chi
  have key : ∀ x y z : Fin (2 ^ 1), (x.val * (bxor y z).val) % 2 = (x.val * y.val + x.val * z.val) % 2 := by
    decide
  have hsum : (∑ t, (r t).val * (xorR a R t).val) % 2 =
      ((∑ t, (r t).val * (a t).val) + ∑ t, (r t).val * (R t).val) % 2 := by
    rw [← Finset.sum_add_distrib]
    conv_lhs => rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    simp only [xorR]
    rw [key, Nat.add_comm]
  rw [neg_one_pow_mod2' (∑ t, (r t).val * (xorR a R t).val), hsum, ← neg_one_pow_mod2', pow_add]
  ring

lemma tau_ev (q : Q) (H : DStd M n) (r a : OutReg M l 1) :
    permMat (tauR a) *ᵥ ev A' q H r = chi r a • ev A' q H r := by
  funext i
  rw [perm_apply, Pi.smul_apply, smul_eq_mul]
  have hs : (tauR (Wk := Q × A'.A) (Dr := DStd M n) a).symm i = tauR a i := by
    simp [tauR, tauRest, Function.Involutive.toPerm_symm]
  rw [hs]
  simp only [ev, tauR, tauRest, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id,
    Function.Involutive.coe_toPerm]
  split_ifs
  · rw [hadAmp_xor]
  · simp

lemma chi_sq (r a : OutReg M l 1) : chi r a * chi r a = 1 := by
  unfold chi; rw [← pow_add, ← two_mul, pow_mul]; simp

lemma star_chi (r a : OutReg M l 1) : star (chi r a) = chi r a := by
  unfold chi; simp

lemma dot_perm {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι ≃ ι) (u v : ι → ℂ) :
    star (permMat σ *ᵥ u) ⬝ᵥ (permMat σ *ᵥ v) = star u ⬝ᵥ v := by
  simp only [dotProduct, Pi.star_apply, perm_apply]
  exact Equiv.sum_comp σ.symm (fun i => star (u i) * v i)

lemma ev_orth_r (yH : DStd M n → Fin (2 ^ n)) (S : ℕ) (q q' : Q) (H H' : DStd M n)
    (r r' : OutReg M l 1) (hr : r ≠ r') :
    star ((piFT A' yH * piReset) ^ S *ᵥ ev A' q H r) ⬝ᵥ ((piFT A' yH * piReset) ^ S *ᵥ ev A' q' H' r') = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, r t ≠ r' t := by
    by_contra h; push_neg at h; exact hr (funext h)
  let a : OutReg M l 1 := fun t' => if t' = t then ⟨1, by norm_num⟩ else ⟨0, by norm_num⟩
  have hchi : chi r a * chi r' a = -1 := by
    unfold chi
    rw [← pow_add, ← Finset.sum_add_distrib]
    rw [Finset.sum_eq_single t]
    · simp only [a, if_true]
      have : ∀ x y : Fin (2 ^ 1), x ≠ y → (x.val * 1 + y.val * 1) = 1 := by decide
      rw [this _ _ ht]; norm_num
    · intro t' _ ht'; simp [a, ht']
    · simp
  set X := (piFT A' yH * piReset) ^ S with hX
  have h1 : star (X *ᵥ ev A' q H r) ⬝ᵥ (X *ᵥ ev A' q' H' r') =
      star (permMat (tauR a) *ᵥ (X *ᵥ ev A' q H r)) ⬝ᵥ (permMat (tauR a) *ᵥ (X *ᵥ ev A' q' H' r')) :=
    (dot_perm _ _ _).symm
  have h2 : ∀ q0 H0 r0, permMat (tauR a) *ᵥ (X *ᵥ ev A' q0 H0 r0) = chi r0 a • (X *ᵥ ev A' q0 H0 r0) := by
    intro q0 H0 r0
    rw [Matrix.mulVec_mulVec, ← X_tau A' yH a S, ← Matrix.mulVec_mulVec, tau_ev, Matrix.mulVec_smul]
  rw [h2, h2, star_smul, smul_dotProduct, dotProduct_smul, star_chi, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, hchi] at h1
  linear_combination h1 / 2

lemma PD_ev (q : Q) (H H0 : DStd M n) (r : OutReg M l 1) :
    PD H0 *ᵥ ev A' q H r = if H = H0 then ev A' q H r else 0 := by
  funext i
  rw [PD, Matrix.mulVec_diagonal]
  by_cases h : H = H0
  · rw [if_pos h]
    by_cases hi : i.2.2.1 = H0
    · rw [if_pos hi, one_mul]
    · rw [if_neg hi, zero_mul]; simp only [ev]; rw [if_neg]; intro hc; exact hi (hc.2.1.trans h)
  · rw [if_neg h, Pi.zero_apply]
    by_cases hi : i.2.2.1 = H0
    · rw [if_pos hi, one_mul]; simp only [ev]; rw [if_neg]; intro hc; exact h (hc.2.1.symm.trans hi)
    · rw [if_neg hi, zero_mul]

lemma ev_orth_H (yH : DStd M n → Fin (2 ^ n)) (S : ℕ) (q q' : Q) (H H' : DStd M n)
    (r r' : OutReg M l 1) (hH : H ≠ H') :
    star ((piFT A' yH * piReset) ^ S *ᵥ ev A' q H r) ⬝ᵥ ((piFT A' yH * piReset) ^ S *ᵥ ev A' q' H' r') = 0 := by
  set X := (piFT A' yH * piReset) ^ S with hX
  have h1 : X *ᵥ ev A' q H r = PD H *ᵥ (X *ᵥ ev A' q H r) := by
    rw [Matrix.mulVec_mulVec, ← X_PD A' yH H S, ← Matrix.mulVec_mulVec, PD_ev, if_pos rfl]
  have h2 : PD H *ᵥ (X *ᵥ ev A' q' H' r') = 0 := by
    rw [Matrix.mulVec_mulVec, ← X_PD A' yH H S, ← Matrix.mulVec_mulVec, PD_ev, if_neg (Ne.symm hH),
      Matrix.mulVec_zero]
  rw [h1, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
  have hPD : (PD H : Matrix (Sys8 (Q × A'.A) (DStd M n) M l) (Sys8 (Q × A'.A) (DStd M n) M l) ℂ)ᴴ = PD H := by
    rw [PD, Matrix.diagonal_conjTranspose]
    congr 1; funext i; simp only [Pi.star_apply]; split_ifs <;> simp
  rw [hPD, h2, dotProduct_zero]

lemma nsq_orth_sum {κ : Type*} [Fintype κ] [DecidableEq κ]
    (u : κ → Sys8 (Q × A'.A) (DStd M n) M l → ℂ)
    (h : ∀ k k', k ≠ k' → star (u k) ⬝ᵥ u k' = 0) :
    nsq (∑ k, u k) = ∑ k, nsq (u k) := by
  apply Complex.ofReal_injective
  push_cast
  rw [nsq_eq_dot, star_sum, sum_dotProduct]
  simp only [dotProduct_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single k, nsq_eq_dot]
  · intro k' _ hk'; exact h k k' (Ne.symm hk')
  · simp

lemma nsq_cs {κ : Type*} [Fintype κ] (a : κ → ℂ) (w : κ → Sys8 (Q × A'.A) (DStd M n) M l → ℂ) :
    nsq (∑ k, a k • w k) ≤ (∑ k, Complex.normSq (a k)) * ∑ k, nsq (w k) := by
  unfold nsq
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_eq_norm_sq]
  have h1 : ‖∑ k, a k * w k i‖ ≤ ∑ k, ‖a k‖ * ‖w k i‖ := by
    refine le_trans (norm_sum_le _ _) ?_
    apply Finset.sum_le_sum; intro k _; rw [norm_mul]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖a k‖) (fun k => ‖w k i‖)
  calc ‖∑ k, a k * w k i‖ ^ 2 ≤ (∑ k, ‖a k‖ * ‖w k i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ k, ‖a k‖ ^ 2) * ∑ k, ‖w k i‖ ^ 2 := h2

lemma hadAmp_symm (r R : OutReg M l 1) : hadAmp r R = hadAmp R r := by
  unfold hadAmp
  congr 2
  apply Finset.sum_congr rfl; intro t _; ring

lemma sum_hadAmp (R : OutReg M l 1) :
    ∑ r, hadAmp r R = if R = (fun _ => 0) then
      (((Real.sqrt (Fintype.card (OutReg M l 1) : ℝ)) : ℝ) : ℂ) else 0 := by
  have h := N82.hadamard_orth (M := M) (l := l) R (fun _ => 0)
  have h0 : ∀ q : OutReg M l 1, hadAmp (fun _ => (0 : Fin (2 ^ 1))) q =
      (((Real.sqrt (Fintype.card (OutReg M l 1) : ℝ))⁻¹ : ℝ) : ℂ) := by
    intro q; unfold hadAmp; simp
  simp only [h0, Complex.star_def, Complex.conj_ofReal, ← Finset.sum_mul] at h
  simp only [hadAmp_symm _ R]
  have hpos : (0 : ℝ) < Real.sqrt (Fintype.card (OutReg M l 1) : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hc : ((((Real.sqrt (Fintype.card (OutReg M l 1) : ℝ))⁻¹ : ℝ) : ℂ)) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; exact inv_ne_zero hpos.ne'
  have hc' : (((Real.sqrt (Fintype.card (OutReg M l 1) : ℝ))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (Fintype.card (OutReg M l 1) : ℝ)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
  split_ifs with hR
  · rw [if_pos hR] at h
    calc ∑ x, hadAmp R x = (∑ x, hadAmp R x) * ((((Real.sqrt (Fintype.card (OutReg M l 1) : ℝ))⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt (Fintype.card (OutReg M l 1) : ℝ)) : ℝ) : ℂ)) := by rw [hc', mul_one]
      _ = ((∑ x, hadAmp R x) * (((Real.sqrt (Fintype.card (OutReg M l 1) : ℝ))⁻¹ : ℝ) : ℂ)) *
          (((Real.sqrt (Fintype.card (OutReg M l 1) : ℝ)) : ℝ) : ℂ) := by ring
      _ = (((Real.sqrt (Fintype.card (OutReg M l 1) : ℝ)) : ℝ) : ℂ) := by rw [h, one_mul]
  · rw [if_neg hR] at h
    exact (mul_eq_zero.mp h).resolve_right hc

/-- The normalization of the advice state. -/
noncomputable def cpsi (M n l : ℕ) : ℂ :=
  (((Real.sqrt ((Fintype.card (DStd M n) : ℝ) * Fintype.card (OutReg M l 1)))⁻¹ : ℝ) : ℂ)

lemma adviceVec_decomp (adv : DStd M n → OutReg M l 1 → Q → ℂ) :
    adviceVec A' adv = ∑ p : DStd M n × OutReg M l 1,
      cpsi M n l • ∑ q, adv p.1 p.2 q • ev A' q p.1 p.2 := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  unfold adviceVec ev cpsi
  rw [Fintype.sum_prod_type]
  by_cases hc : i.1.2 = A'.a0 ∧ i.2.2.2.1 = tup0 ∧ i.2.2.2.2.val = 0
  · rw [if_pos hc]
    rw [Finset.sum_eq_single i.2.2.1]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      congr 1
      rw [Finset.sum_eq_single i.1.1]
      · rw [if_pos ⟨Prod.ext rfl hc.1, rfl, hc.2.1, hc.2.2⟩]
      · intro q _ hq
        rw [if_neg, mul_zero]
        intro h; exact hq (congrArg Prod.fst h.1).symm
      · simp
    · intro H _ hH
      apply Finset.sum_eq_zero
      intro r _
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro q _
      rw [if_neg, mul_zero]
      intro h; exact hH h.2.1.symm
    · simp
  · rw [if_neg hc]
    symm
    apply Finset.sum_eq_zero
    intro H _
    apply Finset.sum_eq_zero
    intro r _
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro q _
    rw [if_neg, mul_zero]
    intro h
    exact hc ⟨congrArg Prod.snd h.1, h.2.2.1, h.2.2.2⟩

lemma vq_decomp (q : Q) :
    vq A' q = ∑ p : DStd M n × OutReg M l 1,
      ((((Real.sqrt (Fintype.card (OutReg M l 1) : ℝ))⁻¹ : ℝ) : ℂ)) • ev A' q p.1 p.2 := by
  classical
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i.2.2.1]
  · have h1 : ∀ r : OutReg M l 1, ev A' q i.2.2.1 r i =
        if (i.1 = (q, A'.a0) ∧ i.2.2.2.1 = tup0 ∧ i.2.2.2.2.val = 0) then hadAmp r i.2.1 else 0 := by
      intro r
      simp only [ev]
      by_cases h : i.1 = (q, A'.a0) ∧ i.2.2.2.1 = tup0 ∧ i.2.2.2.2.val = 0
      · rw [if_pos ⟨h.1, trivial, h.2.1, h.2.2⟩, if_pos h]
      · rw [if_neg (fun h' => h ⟨h'.1, h'.2.2.1, h'.2.2.2⟩), if_neg h]
    simp only [h1]
    rw [← Finset.mul_sum]
    have hpos : (0 : ℝ) < Real.sqrt (Fintype.card (OutReg M l 1) : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
    by_cases h : i.1 = (q, A'.a0) ∧ i.2.2.2.1 = tup0 ∧ i.2.2.2.2.val = 0
    · simp only [if_pos h]
      rw [sum_hadAmp]
      simp only [vq, goodS]
      by_cases hR : i.2.1 = fun _ => 0
      · rw [if_pos hR, if_pos]
        · rw [← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
        · refine ⟨congrArg Prod.fst h.1, congrArg Prod.snd h.1, ?_, h.2.1, h.2.2⟩
          intro t; rw [hR]; rfl
      · rw [if_neg hR, if_neg, mul_zero]
        intro h'
        apply hR
        funext t
        exact Fin.ext (h'.2.2.1 t)
    · simp only [if_neg h, Finset.sum_const_zero, mul_zero]
      simp only [vq, goodS]
      rw [if_neg]
      intro h'
      exact h ⟨Prod.ext h'.1 h'.2.1, h'.2.2.2.1, h'.2.2.2.2⟩
  · intro H _ hH
    apply Finset.sum_eq_zero
    intro r _
    simp only [ev]
    rw [if_neg, mul_zero]
    intro h; exact hH h.2.1.symm
  · simp

lemma nsq_smul (c : ℂ) (v : Sys8 (Q × A'.A) (DStd M n) M l → ℂ) :
    nsq (c • v) = Complex.normSq c * nsq v := by
  unfold nsq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul]

lemma pUniform_eq (yH : DStd M n → Fin (2 ^ n)) (S : ℕ) :
    pUniform A' yH S = cR Q M n * ∑ q, nsq ((piFT A' yH * piReset) ^ S *ᵥ vq A' q) := by
  unfold pUniform
  have hXH : (piReset * piFT A' yH) ^ S = ((piFT A' yH * piReset) ^ S)ᴴ := by
    rw [Matrix.conjTranspose_pow, Matrix.conjTranspose_mul, (piFT_herm A' yH).eq, piReset_herm.eq]
  rw [hXH, rhoStd_decomp, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, proj_conj, Complex.real_smul,
    Complex.re_ofReal_mul, trace_proj_re]
  rfl

lemma ev_orth (yH : DStd M n → Fin (2 ^ n)) (S : ℕ) (q q' : Q) (p p' : DStd M n × OutReg M l 1)
    (hp : p ≠ p') :
    star ((piFT A' yH * piReset) ^ S *ᵥ ev A' q p.1 p.2) ⬝ᵥ
      ((piFT A' yH * piReset) ^ S *ᵥ ev A' q' p'.1 p'.2) = 0 := by
  by_cases h1 : p.1 = p'.1
  · have h2 : p.2 ≠ p'.2 := fun h2 => hp (Prod.ext h1 h2)
    exact ev_orth_r A' yH S q q' _ _ _ _ h2
  · exact ev_orth_H A' yH S q q' _ _ _ _ h1

lemma pFlip_le (yH : DStd M n → Fin (2 ^ n)) (adv : DStd M n → OutReg M l 1 → Q → ℂ)
    (hadv : IsAdvice adv) (S : ℕ) (hQ0 : 0 < Fintype.card Q) :
    pFlip A' yH adv S ≤ (Fintype.card Q : ℝ) * pUniform A' yH S := by
  classical
  set X := (piFT A' yH * piReset) ^ S with hX
  have hF : pFlip A' yH adv S = nsq (X *ᵥ adviceVec A' adv) := rfl
  rw [hF, pUniform_eq, adviceVec_decomp, ← hX]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
  -- orthogonal decomposition of the advice side
  rw [nsq_orth_sum A']
  swap
  · intro p p' hp
    have hz : ∀ x x1, star (X *ᵥ ev A' x p.1 p.2) ⬝ᵥ (X *ᵥ ev A' x1 p'.1 p'.2) = 0 :=
      fun x x1 => ev_orth A' yH S x x1 p p' hp
    rw [star_smul, smul_dotProduct, dotProduct_smul, star_sum, sum_dotProduct]
    simp only [dotProduct_sum, star_smul, smul_dotProduct, dotProduct_smul, hz,
      smul_zero, Finset.sum_const_zero]
  -- orthogonal decomposition of the uniform side
  have hU : ∀ q : Q, nsq (X *ᵥ vq A' q) = ∑ p : DStd M n × OutReg M l 1,
      Complex.normSq ((((Real.sqrt (Fintype.card (OutReg M l 1) : ℝ))⁻¹ : ℝ) : ℂ)) *
        nsq (X *ᵥ ev A' q p.1 p.2) := by
    intro q
    rw [vq_decomp, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul]
    rw [nsq_orth_sum A']
    · apply Finset.sum_congr rfl; intro p _; rw [nsq_smul A']
    · intro p p' hp
      rw [star_smul, smul_dotProduct, dotProduct_smul, ev_orth A' yH S _ _ p p' hp, smul_zero, smul_zero]
  simp only [hU]
  -- the Cauchy–Schwarz bound on each block
  have hB : ∀ p : DStd M n × OutReg M l 1, nsq (cpsi M n l • ∑ q, adv p.1 p.2 q • (X *ᵥ ev A' q p.1 p.2)) ≤
      Complex.normSq (cpsi M n l) * ∑ q, nsq (X *ᵥ ev A' q p.1 p.2) := by
    intro p
    rw [nsq_smul A']
    apply mul_le_mul_of_nonneg_left _ (Complex.normSq_nonneg _)
    refine le_trans (nsq_cs A' _ _) ?_
    rw [show (∑ q, Complex.normSq (adv p.1 p.2 q)) = 1 from hadv p.1 p.2, one_mul]
  refine le_trans (Finset.sum_le_sum (fun p _ => hB p)) ?_
  -- compare the constants
  have hRpos : (0 : ℝ) < Fintype.card (OutReg M l 1) := by exact_mod_cast Fintype.card_pos
  have hDpos : (0 : ℝ) < Fintype.card (DStd M n) := by exact_mod_cast Fintype.card_pos
  have hQpos : (0 : ℝ) < Fintype.card Q := by exact_mod_cast hQ0
  have hc1 : Complex.normSq (cpsi M n l) =
      ((Fintype.card (DStd M n) : ℝ) * Fintype.card (OutReg M l 1))⁻¹ := by
    unfold cpsi
    rw [Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hc2 : Complex.normSq ((((Real.sqrt (Fintype.card (OutReg M l 1) : ℝ))⁻¹ : ℝ) : ℂ)) =
      ((Fintype.card (OutReg M l 1) : ℝ))⁻¹ := by
    rw [Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [hc1, hc2, ← Finset.mul_sum]
  simp only [← Finset.mul_sum]
  have hcomm : ∑ q : Q, ∑ p : DStd M n × OutReg M l 1, nsq (X *ᵥ ev A' q p.1 p.2) =
      ∑ p : DStd M n × OutReg M l 1, ∑ q : Q, nsq (X *ᵥ ev A' q p.1 p.2) := Finset.sum_comm
  rw [hcomm]
  unfold cR
  apply le_of_eq
  field_simp

end main

end N83

open N83

theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ} [NeZero M] (A' : AdvAlg Q M l n)
    (yH : DStd M n → Fin (2 ^ n)) (adv : DStd M n → OutReg M l 1 → Q → ℂ) (hadv : IsAdvice adv)
    (S : ℕ) (hS : 1 ≤ S) (hQ : Fintype.card Q = 2 ^ S) :
    pFlip A' yH adv 1 ≤ 2 * (pUniform A' yH S) ^ ((1 : ℝ) / (2 * (S : ℝ) - 1)) := by
  have h1 := l82 A' yH adv hadv S hS
  have hQ0 : 0 < Fintype.card Q := by rw [hQ]; positivity
  have h2 := pFlip_le A' yH adv hadv S hQ0
  rw [hQ] at h2
  push_cast at h2
  have hF0 : 0 ≤ pFlip A' yH adv S := by
    unfold pFlip; exact Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)
  have h2S : (0 : ℝ) < 2 ^ S := by positivity
  have hU0 : 0 ≤ pUniform A' yH S := by
    by_contra h
    push_neg at h
    have : (2 : ℝ) ^ S * pUniform A' yH S < 0 := mul_neg_of_pos_of_neg h2S h
    linarith
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have he : 0 < 2 * (S : ℝ) - 1 := by linarith
  set e : ℝ := (1 : ℝ) / (2 * (S : ℝ) - 1) with he_def
  have he0 : 0 ≤ e := by rw [he_def]; positivity
  have h3 : (pFlip A' yH adv S) ^ e ≤ ((2 : ℝ) ^ S * pUniform A' yH S) ^ e :=
    Real.rpow_le_rpow hF0 h2 he0
  rw [Real.mul_rpow (by positivity) hU0] at h3
  have h4 : ((2 : ℝ) ^ S) ^ e ≤ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hle : (S : ℝ) * e ≤ 1 := by
      rw [he_def, mul_one_div, div_le_one he]
      linarith
    calc (2 : ℝ) ^ ((S : ℝ) * e) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
      _ = 2 := Real.rpow_one 2
  have hUe : 0 ≤ (pUniform A' yH S) ^ e := Real.rpow_nonneg hU0 e
  calc pFlip A' yH adv 1 ≤ (pFlip A' yH adv S) ^ e := h1
    _ ≤ ((2 : ℝ) ^ S) ^ e * (pUniform A' yH S) ^ e := h3
    _ ≤ 2 * (pUniform A' yH S) ^ e := mul_le_mul_of_nonneg_right h4 hUe
