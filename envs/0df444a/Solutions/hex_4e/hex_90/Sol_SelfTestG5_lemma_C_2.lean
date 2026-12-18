-- Prove2me | solution 1 for SelfTestG5.lemma_C_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:20:16.888831+00:00
-- url     : https://prove2.me/submissions/f0cc93aa-2386-4cb8-b284-3a753ab12eb1

import Mathlib
import Definitions.hex_ad.hex_47.Def_SelfTestG5_Game
import Definitions.hex_bc.hex_a2.Def_SelfTestG5_Extraction
import Definitions.hex_fa.hex_47.Def_SelfTestG5_Circuit
import Definitions.hex_46.hex_47.Def_SelfTestG5_Support

open Matrix
open scoped Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace W59C2

open SelfTestG5

section Ops

variable {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιE] [DecidableEq ιE]

theorem aliceOp_apply (X : Matrix ιA ιA ℂ) (v : (ιA × ιB) × ιE → ℂ) (p : ιA) (q : ιB) (e : ιE) :
    ((aliceOp X : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) *ᵥ v) ((p, q), e) =
      ∑ p', X p p' * v ((p', q), e) := by
  simp only [aliceOp, mulVec, dotProduct, kroneckerMap_apply, one_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

theorem bobOp_apply (Y : Matrix ιB ιB ℂ) (v : (ιA × ιB) × ιE → ℂ) (p : ιA) (q : ιB) (e : ιE) :
    ((bobOp Y : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) *ᵥ v) ((p, q), e) =
      ∑ q', Y q q' * v ((p, q'), e) := by
  simp only [bobOp, mulVec, dotProduct, kroneckerMap_apply, one_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, one_mul]

theorem aliceOp_mul (X X' : Matrix ιA ιA ℂ) :
    (aliceOp (X * X') : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) =
      aliceOp X * aliceOp X' := by
  unfold aliceOp
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, one_mul]

theorem bobOp_mul (Y Y' : Matrix ιB ιB ℂ) :
    (bobOp (Y * Y') : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) = bobOp Y * bobOp Y' := by
  unfold bobOp
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, one_mul]

theorem aliceOp_bobOp (X : Matrix ιA ιA ℂ) (Y : Matrix ιB ιB ℂ) :
    (aliceOp X : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) * bobOp Y = jointOp X Y := by
  unfold aliceOp bobOp jointOp
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, one_mul]

theorem bobOp_aliceOp (X : Matrix ιA ιA ℂ) (Y : Matrix ιB ιB ℂ) :
    (bobOp Y : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) * aliceOp X = jointOp X Y := by
  unfold aliceOp bobOp jointOp
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, one_mul]

theorem aliceOp_add (X X' : Matrix ιA ιA ℂ) :
    (aliceOp (X + X') : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) = aliceOp X + aliceOp X' := by
  unfold aliceOp; rw [add_kronecker, add_kronecker]

theorem bobOp_add (Y Y' : Matrix ιB ιB ℂ) :
    (bobOp (Y + Y') : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) = bobOp Y + bobOp Y' := by
  unfold bobOp; rw [kronecker_add, add_kronecker]

theorem aliceOp_one :
    (aliceOp (1 : Matrix ιA ιA ℂ) : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) = 1 := by
  unfold aliceOp; rw [one_kronecker_one, one_kronecker_one]

theorem bobOp_one :
    (bobOp (1 : Matrix ιB ιB ℂ) : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) = 1 := by
  unfold bobOp; rw [one_kronecker_one, one_kronecker_one]

theorem aliceOp_sub (X X' : Matrix ιA ιA ℂ) :
    (aliceOp (X - X') : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) = aliceOp X - aliceOp X' := by
  rw [eq_sub_iff_add_eq, ← aliceOp_add, sub_add_cancel]

theorem bobOp_sub (Y Y' : Matrix ιB ιB ℂ) :
    (bobOp (Y - Y') : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) = bobOp Y - bobOp Y' := by
  rw [eq_sub_iff_add_eq, ← bobOp_add, sub_add_cancel]

end Ops

/-- The transpose trick on `Σ_{i<4} |ii⟩η + ϕ`. -/
theorem transpose_trick {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
    (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ)
    (P : Matrix (Fin 5) (Fin 5) ℂ) (hP : Pᵀ = P) :
    (aliceOp (blockOf P) : Matrix _ _ ℂ) *ᵥ c3vec η ϕ = bobOp (blockOf P) *ᵥ c3vec η ϕ := by
  have hs : ∀ i j, P i j = P j i := fun i j => by
    have := congrFun (congrFun hP j) i; simpa [transpose_apply] using this
  funext ⟨⟨p, q⟩, e⟩
  rw [aliceOp_apply, bobOp_apply]
  rcases p with ⟨i, κ⟩ | l <;> rcases q with ⟨j, κ'⟩ | l'
  · simp only [blockOf, Fintype.sum_sum_type, Fintype.sum_prod_type, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, kroneckerMap_apply, submatrix_apply, one_apply, c3vec, Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero, mul_ite, mul_one, mul_zero, ite_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel]
    rw [hs]
  · simp [blockOf, Fintype.sum_sum_type, c3vec]
  · simp [blockOf, Fintype.sum_sum_type, c3vec]
  · simp [blockOf, Fintype.sum_sum_type, c3vec, one_apply]

/-! ### Integer data of the game (as in Corollary 2.5) -/

/-- Table 1 (unnormalized) with integer entries. -/
def aZ : Fin 4 → Fin 5 → Fin 5 → ℤ :=
  ![![![1, -1, 0, 0, 0], ![1, 1, 0, 0, 0], ![0, 0, 1, -1, 0], ![0, 0, 1, 1, 0], ![0, 0, 0, 0, 1]],
    ![![0, 0, 0, 0, 1], ![1, 0, -1, 0, 0], ![1, 0, 1, 0, 0], ![0, 1, 0, -1, 0], ![0, 1, 0, 1, 0]],
    ![![0, 1, -1, 0, 0], ![0, 1, 1, 0, 0], ![1, 0, 0, 0, -1], ![1, 0, 0, 0, 1], ![0, 0, 0, 1, 0]],
    ![![1, 0, 0, -1, 0], ![1, 0, 0, 1, 0], ![0, 0, 1, 0, -1], ![0, 0, 1, 0, 1], ![0, 1, 0, 0, 0]]]

/-- Table 2 (unnormalized), scaled by two, with integer entries. -/
def bZ : Fin 3 → Fin 5 → Fin 5 → ℤ :=
  ![![![2, 0, 0, 0, 0], ![0, 2, 0, 0, 0], ![0, 0, 2, 0, 0], ![0, 0, 0, 2, 0], ![0, 0, 0, 0, 2]],
    ![![-1, -1, -1, 1, 0], ![1, 1, -1, 1, 0], ![-1, 1, -1, -1, 2], ![-1, 1, -1, -1, -2],
      ![1, -1, -1, -1, 0]],
    ![![-1, 1, -1, 1, 0], ![1, 1, 1, 1, 0], ![1, 1, -1, -1, 2], ![1, 1, -1, -1, -2],
      ![-1, 1, 1, -1, 0]]]

def dZ : Fin 5 → ℤ := ![2, 2, 2, 2, 1]

def rawZ (x : Fin 4) (y : Fin 3) (a b : Fin 5) : ℤ := ∑ k, aZ x a k * dZ k * bZ y b k

def nAZ (x : Fin 4) (a : Fin 5) : ℤ := ∑ k, aZ x a k * aZ x a k
def nBZ (y : Fin 3) (b : Fin 5) : ℤ := ∑ k, bZ y b k * bZ y b k

theorem nAZ_pos : ∀ x a, 0 < nAZ x a := by decide
theorem nBZ_pos : ∀ y b, 0 < nBZ y b := by decide

theorem aliceRaw_eq (x : Fin 4) (a : Fin 5) : aliceRaw x a = fun k => (aZ x a k : ℝ) := by
  funext k
  fin_cases x <;> fin_cases a <;> fin_cases k <;> simp [aliceRaw, aZ, e5, Pi.single_apply]

theorem bobRaw_eq (y : Fin 3) (b : Fin 5) : bobRaw y b = fun k => (bZ y b k : ℝ) / 2 := by
  funext k
  fin_cases y <;> fin_cases b <;> fin_cases k <;>
    norm_num [bobRaw, bZ, e5, emb5, c0v, c1v, hv, hpv, d0v, d1v, kv, kpv, Pi.single_apply, Fin.ext_iff]

theorem classical_finite :
    ∀ b0 b1 b2 : Fin 5, ∃ x : Fin 4, ∀ a : Fin 5,
      rawZ x 0 a b0 = 0 ∨ rawZ x 1 a b1 = 0 ∨ rawZ x 2 a b2 = 0 := by
  decide

theorem aliceRaw_dot (x : Fin 4) (a : Fin 5) :
    aliceRaw x a ⬝ᵥ aliceRaw x a = (nAZ x a : ℝ) := by
  rw [aliceRaw_eq]; simp [dotProduct, nAZ]

theorem bobRaw_dot (y : Fin 3) (b : Fin 5) :
    bobRaw y b ⬝ᵥ bobRaw y b = (nBZ y b : ℝ) / 4 := by
  rw [bobRaw_eq]; simp only [dotProduct, nBZ]; push_cast
  rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro k _; ring

/-- The normalizing constant of `u_xa`. -/
noncomputable def cA (x : Fin 4) (a : Fin 5) : ℝ := (Real.sqrt (nAZ x a : ℝ))⁻¹
/-- The normalizing constant of `v_yb` (relative to the doubled integer vector). -/
noncomputable def cB (y : Fin 3) (b : Fin 5) : ℝ := (Real.sqrt ((nBZ y b : ℝ) / 4))⁻¹ / 2

theorem u_eq (x : Fin 4) (a : Fin 5) : u x a = fun k => cA x a * (aZ x a k : ℝ) := by
  funext k
  have h1 := aliceRaw_dot x a
  unfold u SelfTestG5.normalize
  rw [h1, aliceRaw_eq]
  rfl

theorem v_eq (y : Fin 3) (b : Fin 5) : v y b = fun k => cB y b * (bZ y b k : ℝ) := by
  funext k
  have h1 := bobRaw_dot y b
  unfold v SelfTestG5.normalize
  rw [h1, bobRaw_eq]
  simp only [Pi.smul_apply, smul_eq_mul, cB]
  ring

theorem cA_ne (x : Fin 4) (a : Fin 5) : cA x a ≠ 0 := by
  unfold cA
  have := nAZ_pos x a
  have h : (0 : ℝ) < nAZ x a := by exact_mod_cast this
  positivity

theorem cB_ne (y : Fin 3) (b : Fin 5) : cB y b ≠ 0 := by
  unfold cB
  have := nBZ_pos y b
  have h : (0 : ℝ) < nBZ y b := by exact_mod_cast this
  have h4 : (0 : ℝ) < (nBZ y b : ℝ) / 4 := by positivity
  positivity

theorem wip_rawZ (x : Fin 4) (y : Fin 3) (a b : Fin 5) :
    wip x y a b = cA x a * cB y b * (rawZ x y a b : ℝ) := by
  unfold wip Dmat rawZ
  rw [u_eq, v_eq]
  simp only [dotProduct, mulVec_diagonal]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have : ((![2, 2, 2, 2, 1] : Fin 5 → ℝ) k) = (dZ k : ℝ) := by
    fin_cases k <;> simp [dZ]
  rw [this]; ring

theorem win_iff (x : Fin 4) (y : Fin 3) (a b : Fin 5) : win x y a b ↔ rawZ x y a b ≠ 0 := by
  unfold win
  rw [wip_rawZ]
  have h1 := cA_ne x a
  have h2 := cB_ne y b
  constructor
  · intro h hz; apply h; rw [hz]; simp
  · intro h; have : (rawZ x y a b : ℝ) ≠ 0 := by exact_mod_cast h
    exact mul_ne_zero (mul_ne_zero h1 h2) this

/-- `2 / ‖a‖²` for Alice's integer vectors. -/
def mAZ : Fin 4 → Fin 5 → ℤ := ![![1, 1, 1, 1, 2], ![2, 1, 1, 1, 1], ![1, 1, 1, 1, 2], ![1, 1, 1, 1, 2]]
/-- `8 / ‖2b‖²` for Bob's doubled integer vectors. -/
def mBZ : Fin 3 → Fin 5 → ℤ := ![![2, 2, 2, 2, 2], ![2, 2, 1, 1, 2], ![2, 2, 1, 1, 2]]

theorem mAZ_mul : ∀ x a, mAZ x a * nAZ x a = 2 := by decide

theorem aZ_orth : ∀ x : Fin 4, ∀ i j : Fin 5,
    ∑ a, aZ x a i * aZ x a j * mAZ x a = if i = j then 2 else 0 := by decide
theorem bZ_orth : ∀ y : Fin 3, ∀ i j : Fin 5,
    ∑ b, bZ y b i * bZ y b j * mBZ y b = if i = j then 8 else 0 := by decide

theorem cA_sq (x : Fin 4) (a : Fin 5) : cA x a * cA x a = (mAZ x a : ℝ) / 2 := by
  have h := mAZ_mul x a
  have hn : (0 : ℝ) ≤ nAZ x a := by
    have : (0 : ℤ) ≤ nAZ x a := Finset.sum_nonneg (fun k _ => mul_self_nonneg _)
    exact_mod_cast this
  have hr : (mAZ x a : ℝ) * nAZ x a = 2 := by exact_mod_cast h
  have hne : (nAZ x a : ℝ) ≠ 0 := by intro h0; rw [h0] at hr; simp at hr
  unfold cA
  rw [← mul_inv, Real.mul_self_sqrt hn]
  field_simp
  linarith


theorem lose {x : Fin 4} {y : Fin 3} {a b : Fin 5} (h : rawZ x y a b = 0) : ¬ win x y a b := by
  rw [win_iff]; exact fun h' => h' h

/-- `A⋆_xa` as half an integer matrix. -/
def AIm (x : Fin 4) (a : Fin 5) : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j => aZ x a i * aZ x a j * mAZ x a

theorem Astar_int (x : Fin 4) (a : Fin 5) :
    Astar x a = (1 / 2 : ℂ) • (AIm x a).map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp only [Astar, map_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, AIm, of_apply]
  rw [u_eq]
  have h := cA_sq x a
  have : cA x a * (aZ x a i : ℝ) * (cA x a * aZ x a j) = (mAZ x a : ℝ) / 2 * (aZ x a i * aZ x a j) := by
    rw [← h]; ring
  simp only []
  rw [this]
  push_cast
  ring

theorem Astar_symm (x : Fin 4) (a : Fin 5) : (Astar x a)ᵀ = Astar x a := by
  ext i j; simp [Astar, vecMulVec_apply, mul_comm]
theorem u_orth (x : Fin 4) (i j : Fin 5) :
    ∑ a, u x a i * u x a j = if i = j then 1 else 0 := by
  have h : ∀ a, u x a i * u x a j = ((aZ x a i * aZ x a j * mAZ x a : ℤ) : ℝ) / 2 := by
    intro a
    rw [u_eq]
    push_cast
    have := cA_sq x a
    calc cA x a * (aZ x a i : ℝ) * (cA x a * aZ x a j)
        = (cA x a * cA x a) * (aZ x a i * aZ x a j) := by ring
      _ = _ := by rw [this]; ring
  simp only [h]
  rw [← Finset.sum_div]
  rw [← Int.cast_sum, aZ_orth]
  split_ifs <;> norm_num

theorem Astar_sum (x : Fin 4) : ∑ a, Astar x a = 1 := by
  ext i j
  simp only [Matrix.sum_apply, Astar, map_apply, vecMulVec_apply]
  rw [← Complex.ofReal_sum, u_orth, one_apply]
  split_ifs <;> simp


/-! ### `blockOf` algebra -/

theorem blockOf_mul {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (X Y Z : Matrix (Fin 5) (Fin 5) ℂ)
    (h4 : X.submatrix Fin.castSucc Fin.castSucc * Y.submatrix Fin.castSucc Fin.castSucc =
      Z.submatrix Fin.castSucc Fin.castSucc) (h44 : X 4 4 * Y 4 4 = Z 4 4) :
    (blockOf X : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) * blockOf Y = blockOf Z := by
  unfold blockOf
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [← mul_kronecker_mul, h4, Matrix.one_mul, smul_mul_smul_comm, Matrix.one_mul, h44]

theorem blockOf_add {κ ν : Type} [DecidableEq κ] [DecidableEq ν] (X Y : Matrix (Fin 5) (Fin 5) ℂ) :
    (blockOf (X + Y) : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) = blockOf X + blockOf Y := by
  ext p q
  rcases p with ⟨i, κ1⟩ | l <;> rcases q with ⟨j, κ2⟩ | l' <;>
    simp [blockOf, add_mul, add_smul]

theorem blockOf_one {κ ν : Type} [DecidableEq κ] [DecidableEq ν] :
    (blockOf (1 : Matrix (Fin 5) (Fin 5) ℂ) : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) = 1 := by
  ext p q
  rcases p with ⟨i, κ1⟩ | l <;> rcases q with ⟨j, κ2⟩ | l' <;>
    simp [blockOf, one_apply, Fin.castSucc_inj, Prod.ext_iff, ite_and] <;> split_ifs <;> simp_all

theorem blockOf_conjTranspose {κ ν : Type} [DecidableEq κ] [DecidableEq ν]
    (X : Matrix (Fin 5) (Fin 5) ℂ) (hX : Xᴴ = X) :
    (blockOf X : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ)ᴴ = blockOf X := by
  unfold blockOf
  rw [fromBlocks_conjTranspose]
  have h44 : star (X 4 4) = X 4 4 := by
    have := congrFun (congrFun hX 4) 4; simpa [conjTranspose_apply] using this
  have hsub : (X.submatrix Fin.castSucc Fin.castSucc)ᴴ = X.submatrix Fin.castSucc Fin.castSucc := by
    rw [conjTranspose_submatrix, hX]
  simp only [conjTranspose_zero, conjTranspose_kronecker, hsub, conjTranspose_one,
    conjTranspose_smul, h44]

theorem coordProj_eq {κ ν : Type} [DecidableEq κ] [DecidableEq ν] (i : Fin 5) :
    (coordProj i : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) =
      blockOf (Matrix.single i i (1 : ℂ)) := rfl

theorem sum_coordProj {κ ν : Type} [DecidableEq κ] [DecidableEq ν] :
    ∑ i : Fin 5, (coordProj i : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) = 1 := by
  simp only [coordProj_eq]
  rw [Fin.sum_univ_five, ← blockOf_add, ← blockOf_add, ← blockOf_add, ← blockOf_add, ← blockOf_one]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply]

theorem coordProj_herm {κ ν : Type} [DecidableEq κ] [DecidableEq ν] (i : Fin 5) :
    (coordProj i : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ)ᴴ = coordProj i := by
  rw [coordProj_eq, blockOf_conjTranspose]
  rw [conjTranspose_single, star_one]

theorem sum_blockOf_Astar {κ ν : Type} [DecidableEq κ] [DecidableEq ν] (x : Fin 4) :
    ∑ a : Fin 5, (blockOf (Astar x a) : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) = 1 := by
  rw [Fin.sum_univ_five, ← blockOf_add, ← blockOf_add, ← blockOf_add, ← blockOf_add, ← blockOf_one]
  congr 1
  rw [← Astar_sum x, Fin.sum_univ_five]

/-! ### The coordinate-level hypotheses -/

/-- The coordinate space `(ℂ⁴ ⊗ K) ⊕ L`. -/
abbrev XS (k l : ℕ) := (Fin 4 × Fin k) ⊕ Fin l

/-- Everything the proof of Lemma C.2 uses, in the coordinates of Lemma C.1. -/
structure CoordHyp {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
    (At : Fin 4 → Fin 5 → Matrix (XS kA lA) (XS kA lA) ℂ)
    (Bt : Fin 3 → Fin 5 → Matrix (XS kB lB) (XS kB lB) ℂ)
    (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ) : Prop where
  zero : ∀ x y a b, ¬ win x y a b →
    (jointOp (At x a) (Bt y b) : Matrix ((XS kA lA × XS kB lB) × ιE) _ ℂ) *ᵥ c3vec η ϕ = 0
  faithA : ∀ X : Matrix (XS kA lA) (XS kA lA) ℂ,
    (aliceOp X : Matrix ((XS kA lA × XS kB lB) × ιE) _ ℂ) *ᵥ c3vec η ϕ = 0 → X = 0
  faithB : ∀ Y : Matrix (XS kB lB) (XS kB lB) ℂ,
    (bobOp Y : Matrix ((XS kA lA × XS kB lB) × ιE) _ ℂ) *ᵥ c3vec η ϕ = 0 → Y = 0
  sumA : ∀ x, ∑ a, At x a = 1
  sumB : ∀ y, ∑ b, Bt y b = 1
  herA : ∀ x a, (At x a)ᴴ = At x a
  herB : ∀ y b, (Bt y b)ᴴ = Bt y b
  knownA : ∀ x a, (x.val ≤ 1 ∨ a.val ≤ 1) → At x a = blockOf (Astar x a)
  knownB : ∀ i, Bt 0 i = coordProj i

section UseHyp

variable {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {At : Fin 4 → Fin 5 → Matrix (XS kA lA) (XS kA lA) ℂ}
  {Bt : Fin 3 → Fin 5 → Matrix (XS kB lB) (XS kB lB) ℂ}
  {η : (Fin kA × Fin kB) × ιE → ℂ} {ϕ : (Fin lA × Fin lB) × ιE → ℂ}

/-- Alice's effects against Bob's labels. -/
theorem GA (H : CoordHyp At Bt η ϕ) (x : Fin 4) (a b : Fin 5) (hl : ¬ win x 0 a b) :
    At x a * coordProj b = 0 := by
  apply H.faithA
  rw [aliceOp_mul, ← mulVec_mulVec, coordProj_eq,
    transpose_trick η ϕ _ (by rw [transpose_single]), mulVec_mulVec, aliceOp_bobOp,
    ← coordProj_eq, ← H.knownB]
  exact H.zero x 0 a b hl

/-- Bob's effects against Alice's known effects. -/
theorem GB (H : CoordHyp At Bt η ϕ) (x : Fin 4) (y : Fin 3) (a b : Fin 5)
    (hk : x.val ≤ 1 ∨ a.val ≤ 1) (hl : ¬ win x y a b) :
    Bt y b * blockOf (Astar x a) = 0 := by
  apply H.faithB
  rw [bobOp_mul, ← mulVec_mulVec, ← transpose_trick η ϕ (Astar x a) (Astar_symm x a),
    mulVec_mulVec, bobOp_aliceOp, ← H.knownA x a hk]
  exact H.zero x y a b hl

/-- A pair of effects supported in `Π` whose other effects are orthogonal to `Π` sums to `Π`. -/
theorem pair_sum {n : Type} [Fintype n] [DecidableEq n] (E : Fin 5 → Matrix n n ℂ) (Pp : Matrix n n ℂ)
    (s1 s2 : Fin 5) (hne : s1 ≠ s2) (hsum : ∑ t, E t = 1) (hE : ∀ t, (E t)ᴴ = E t) (hPp : Ppᴴ = Pp)
    (h1 : E s1 * Pp = E s1) (h2 : E s2 * Pp = E s2) (h0 : ∀ t, t ≠ s1 → t ≠ s2 → E t * Pp = 0) :
    E s1 + E s2 = Pp := by
  have : (∑ t, E t) * Pp = E s1 + E s2 := by
    rw [Finset.sum_mul, Fintype.sum_eq_add s1 s2 hne (fun t ht => h0 t ht.1 ht.2), h1, h2]
  rw [hsum, Matrix.one_mul] at this
  rw [this]

end UseHyp

/-! ### Numerical matrices for Bob's pair supports -/

def hZ : Fin 5 → ℤ := ![-1, 1, -1, -1, 0]
def kZ : Fin 5 → ℤ := ![1, 1, -1, -1, 0]
def HZ : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j => hZ i * hZ j + if i = 4 ∧ j = 4 then 4 else 0
def KZ : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j => kZ i * kZ j + if i = 4 ∧ j = 4 then 4 else 0

/-- `hhᵀ + e₄e₄ᵀ`. -/
noncomputable def HH : Matrix (Fin 5) (Fin 5) ℂ := (1 / 4 : ℂ) • HZ.map (Int.cast : ℤ → ℂ)
/-- `kkᵀ + e₄e₄ᵀ`. -/
noncomputable def KK : Matrix (Fin 5) (Fin 5) ℂ := (1 / 4 : ℂ) • KZ.map (Int.cast : ℤ → ℂ)

theorem numeric_mul {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (Xi Yi Zi : Matrix (Fin 5) (Fin 5) ℤ)
    (h4 : Xi.submatrix Fin.castSucc Fin.castSucc * Yi.submatrix Fin.castSucc Fin.castSucc =
      Zi.submatrix Fin.castSucc Fin.castSucc) (h44 : Xi 4 4 * Yi 4 4 = Zi 4 4) :
    (blockOf ((1 / 2 : ℂ) • Xi.map (Int.cast : ℤ → ℂ)) :
        Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) *
      blockOf ((1 / 2 : ℂ) • Yi.map (Int.cast : ℤ → ℂ)) =
      blockOf ((1 / 4 : ℂ) • Zi.map (Int.cast : ℤ → ℂ)) := by
  apply blockOf_mul
  · ext i j
    have := congrFun (congrFun h4 i) j
    simp only [mul_apply, submatrix_apply, Matrix.smul_apply, map_apply, smul_eq_mul] at this ⊢
    have hc : ((∑ k, Xi (Fin.castSucc i) (Fin.castSucc k) * Yi (Fin.castSucc k) (Fin.castSucc j) : ℤ) : ℂ)
        = (Zi (Fin.castSucc i) (Fin.castSucc j) : ℂ) := by exact_mod_cast this
    push_cast at hc
    rw [← hc, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _; ring
  · simp only [Matrix.smul_apply, map_apply, smul_eq_mul]
    have hc : ((Xi 4 4 * Yi 4 4 : ℤ) : ℂ) = (Zi 4 4 : ℂ) := by exact_mod_cast h44
    push_cast at hc
    rw [← hc]; ring

theorem sum3_int (x : Fin 4) (a b c : Fin 5) :
    Astar x a + Astar x b + Astar x c =
      (1 / 2 : ℂ) • (AIm x a + AIm x b + AIm x c).map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp only [Astar_int, Matrix.add_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
  push_cast; ring

theorem PW_mul {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] :
    (blockOf (Astar 0 0 + Astar 0 3 + Astar 0 4) : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) *
      blockOf (Astar 1 0 + Astar 1 2 + Astar 1 3) = blockOf HH ∧
    (blockOf (Astar 1 0 + Astar 1 2 + Astar 1 3) : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) *
      blockOf (Astar 0 0 + Astar 0 3 + Astar 0 4) = blockOf HH := by
  rw [sum3_int, sum3_int, HH]
  exact ⟨numeric_mul _ _ _ (by decide) (by decide), numeric_mul _ _ _ (by decide) (by decide)⟩

theorem QW_mul {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] :
    (blockOf (Astar 0 1 + Astar 0 3 + Astar 0 4) : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) *
      blockOf (Astar 1 0 + Astar 1 1 + Astar 1 3) = blockOf KK ∧
    (blockOf (Astar 1 0 + Astar 1 1 + Astar 1 3) : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) *
      blockOf (Astar 0 1 + Astar 0 3 + Astar 0 4) = blockOf KK := by
  rw [sum3_int, sum3_int, KK]
  exact ⟨numeric_mul _ _ _ (by decide) (by decide), numeric_mul _ _ _ (by decide) (by decide)⟩

theorem HH_herm : HHᴴ = HH := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [HH, HZ, hZ, conjTranspose_apply]

theorem KK_herm : KKᴴ = KK := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [KK, KZ, kZ, conjTranspose_apply]

section Pairs

variable {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {At : Fin 4 → Fin 5 → Matrix (XS kA lA) (XS kA lA) ℂ}
  {Bt : Fin 3 → Fin 5 → Matrix (XS kB lB) (XS kB lB) ℂ}
  {η : (Fin kA × Fin kB) × ιE → ℂ} {ϕ : (Fin lA × Fin lB) × ιE → ℂ}

theorem alice_supp (H : CoordHyp At Bt η ϕ) (x : Fin 4) (a b1 b2 : Fin 5) (hne : b1 ≠ b2)
    (hz : ∀ b, b ≠ b1 → b ≠ b2 → rawZ x 0 a b = 0) :
    At x a * (coordProj b1 + coordProj b2) = At x a := by
  conv_rhs => rw [← Matrix.mul_one (At x a), ← sum_coordProj, Finset.mul_sum,
    Fintype.sum_eq_add b1 b2 hne (fun b hb => GA H x a b (lose (hz b hb.1 hb.2)))]
  rw [Matrix.mul_add]

theorem alice_orth (H : CoordHyp At Bt η ϕ) (x : Fin 4) (a b1 b2 : Fin 5)
    (hz : rawZ x 0 a b1 = 0 ∧ rawZ x 0 a b2 = 0) :
    At x a * (coordProj b1 + coordProj b2) = 0 := by
  rw [Matrix.mul_add, GA H x a b1 (lose hz.1), GA H x a b2 (lose hz.2), add_zero]

theorem bob_expand (H : CoordHyp At Bt η ϕ) (x : Fin 4) (y : Fin 3) (b : Fin 5) :
    Bt y b = ∑ a, Bt y b * blockOf (Astar x a) := by
  rw [← Finset.mul_sum, sum_blockOf_Astar, Matrix.mul_one]

theorem bob_supp (H : CoordHyp At Bt η ϕ) (x : Fin 4) (hx : x.val ≤ 1) (y : Fin 3) (b : Fin 5)
    (a1 a2 a3 : Fin 5) (hd : a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3)
    (hl : ∀ a, a ≠ a1 → a ≠ a2 → a ≠ a3 → rawZ x y a b = 0) :
    Bt y b * blockOf (Astar x a1 + Astar x a2 + Astar x a3) = Bt y b := by
  rw [blockOf_add, blockOf_add, Matrix.mul_add, Matrix.mul_add]
  conv_rhs => rw [bob_expand H x y b]
  rw [← Finset.sum_subset (Finset.subset_univ {a1, a2, a3})]
  · rw [Finset.sum_insert (by simp [hd.1, hd.2.1]), Finset.sum_pair hd.2.2, add_assoc]
  · intro a _ ha
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact GB H x y a b (Or.inl hx) (lose (hl a ha.1 ha.2.1 ha.2.2))

theorem bob_orth (H : CoordHyp At Bt η ϕ) (x : Fin 4) (hx : x.val ≤ 1) (y : Fin 3) (b : Fin 5)
    (a1 a2 a3 : Fin 5) (hl : rawZ x y a1 b = 0 ∧ rawZ x y a2 b = 0 ∧ rawZ x y a3 b = 0) :
    Bt y b * blockOf (Astar x a1 + Astar x a2 + Astar x a3) = 0 := by
  rw [blockOf_add, blockOf_add, Matrix.mul_add, Matrix.mul_add,
    GB H x y a1 b (Or.inl hx) (lose hl.1), GB H x y a2 b (Or.inl hx) (lose hl.2.1),
    GB H x y a3 b (Or.inl hx) (lose hl.2.2)]
  simp

theorem herm_cP2 (b1 b2 : Fin 5) :
    ((coordProj b1 + coordProj b2 : Matrix (XS kA lA) (XS kA lA) ℂ))ᴴ = coordProj b1 + coordProj b2 := by
  rw [conjTranspose_add, coordProj_herm, coordProj_herm]

/-- Alice's pair `{2,3}` at question two acts on `e₀K ⊕ L`. -/
theorem pairA2 (H : CoordHyp At Bt η ϕ) :
    (At 2 2 * (coordProj 0 + coordProj 4) = At 2 2) ∧ (At 2 3 * (coordProj 0 + coordProj 4) = At 2 3) ∧
    At 2 2 + At 2 3 = coordProj 0 + coordProj 4 := by
  have h2 := alice_supp H 2 2 0 4 (by decide) (by decide)
  have h3 := alice_supp H 2 3 0 4 (by decide) (by decide)
  refine ⟨h2, h3, pair_sum (At 2) _ 2 3 (by decide) (H.sumA 2) (H.herA 2) (herm_cP2 0 4) h2 h3 ?_⟩
  intro t h1 h2'
  apply alice_orth H
  revert t; decide

/-- Alice's pair `{2,3}` at question three acts on `e₂K ⊕ L`. -/
theorem pairA3 (H : CoordHyp At Bt η ϕ) :
    (At 3 2 * (coordProj 2 + coordProj 4) = At 3 2) ∧ (At 3 3 * (coordProj 2 + coordProj 4) = At 3 3) ∧
    At 3 2 + At 3 3 = coordProj 2 + coordProj 4 := by
  have h2 := alice_supp H 3 2 2 4 (by decide) (by decide)
  have h3 := alice_supp H 3 3 2 4 (by decide) (by decide)
  refine ⟨h2, h3, pair_sum (At 3) _ 2 3 (by decide) (H.sumA 3) (H.herA 3) (herm_cP2 2 4) h2 h3 ?_⟩
  intro t h1 h2'
  apply alice_orth H
  revert t; decide

/-- Bob's pair `{2,3}` at question one acts on `hK ⊕ L`. -/
theorem pairB1 (H : CoordHyp At Bt η ϕ) :
    (Bt 1 2 * blockOf HH = Bt 1 2) ∧ (Bt 1 3 * blockOf HH = Bt 1 3) ∧ Bt 1 2 + Bt 1 3 = blockOf HH := by
  have hs : ∀ b, (rawZ 0 1 1 b = 0 ∧ rawZ 0 1 2 b = 0 ∧ rawZ 1 1 1 b = 0 ∧ rawZ 1 1 4 b = 0) →
      Bt 1 b * blockOf HH = Bt 1 b := by
    intro b hb
    rw [← (PW_mul (κ := Fin kB) (ν := Fin lB)).1, ← Matrix.mul_assoc,
      bob_supp H 0 (by decide) 1 b 0 3 4 (by decide) (fun a h1 h2 h3 => by
        fin_cases a <;> simp_all),
      bob_supp H 1 (by decide) 1 b 0 2 3 (by decide) (fun a h1 h2 h3 => by
        fin_cases a <;> simp_all)]
  have h2 := hs 2 (by decide)
  have h3 := hs 3 (by decide)
  refine ⟨h2, h3, pair_sum (Bt 1) _ 2 3 (by decide) (H.sumB 1) (H.herB 1)
    (blockOf_conjTranspose _ HH_herm) h2 h3 ?_⟩
  intro t h1 h2'
  have ht : t = 0 ∨ t = 1 ∨ t = 4 := by clear hs h2 h3; revert t; decide
  rcases ht with rfl | rfl | rfl
  · rw [← (PW_mul (κ := Fin kB) (ν := Fin lB)).1, ← Matrix.mul_assoc,
      bob_orth H 0 (by decide) 1 0 0 3 4 (by decide), Matrix.zero_mul]
  · rw [← (PW_mul (κ := Fin kB) (ν := Fin lB)).1, ← Matrix.mul_assoc,
      bob_orth H 0 (by decide) 1 1 0 3 4 (by decide), Matrix.zero_mul]
  · rw [← (PW_mul (κ := Fin kB) (ν := Fin lB)).2, ← Matrix.mul_assoc,
      bob_orth H 1 (by decide) 1 4 0 2 3 (by decide), Matrix.zero_mul]

/-- Bob's pair `{2,3}` at question two acts on `kK ⊕ L`. -/
theorem pairB2 (H : CoordHyp At Bt η ϕ) :
    (Bt 2 2 * blockOf KK = Bt 2 2) ∧ (Bt 2 3 * blockOf KK = Bt 2 3) ∧ Bt 2 2 + Bt 2 3 = blockOf KK := by
  have hs : ∀ b, (rawZ 0 2 0 b = 0 ∧ rawZ 0 2 2 b = 0 ∧ rawZ 1 2 2 b = 0 ∧ rawZ 1 2 4 b = 0) →
      Bt 2 b * blockOf KK = Bt 2 b := by
    intro b hb
    rw [← (QW_mul (κ := Fin kB) (ν := Fin lB)).1, ← Matrix.mul_assoc,
      bob_supp H 0 (by decide) 2 b 1 3 4 (by decide) (fun a h1 h2 h3 => by
        fin_cases a <;> simp_all),
      bob_supp H 1 (by decide) 2 b 0 1 3 (by decide) (fun a h1 h2 h3 => by
        fin_cases a <;> simp_all)]
  have h2 := hs 2 (by decide)
  have h3 := hs 3 (by decide)
  refine ⟨h2, h3, pair_sum (Bt 2) _ 2 3 (by decide) (H.sumB 2) (H.herB 2)
    (blockOf_conjTranspose _ KK_herm) h2 h3 ?_⟩
  intro t h1 h2'
  have ht : t = 0 ∨ t = 1 ∨ t = 4 := by clear hs h2 h3; revert t; decide
  rcases ht with rfl | rfl | rfl
  · rw [← (QW_mul (κ := Fin kB) (ν := Fin lB)).1, ← Matrix.mul_assoc,
      bob_orth H 0 (by decide) 2 0 1 3 4 (by decide), Matrix.zero_mul]
  · rw [← (QW_mul (κ := Fin kB) (ν := Fin lB)).2, ← Matrix.mul_assoc,
      bob_orth H 1 (by decide) 2 1 0 1 3 (by decide), Matrix.zero_mul]
  · rw [← (QW_mul (κ := Fin kB) (ν := Fin lB)).1, ← Matrix.mul_assoc,
      bob_orth H 0 (by decide) 2 4 1 3 4 (by decide), Matrix.zero_mul]

end Pairs

/-! ### Pair coordinates and conditional vectors -/

section PairCoord

theorem kron3_apply {m m' n n' ιE : Type} [Fintype m'] [Fintype n'] [Fintype ιE] [DecidableEq ιE]
    (P : Matrix m m' ℂ) (Q : Matrix n n' ℂ) (v : (m' × n') × ιE → ℂ) (p : m) (q : n) (e : ιE) :
    (((P ⊗ₖ Q) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ v) ((p, q), e) =
      ∑ p', ∑ q', P p p' * Q q q' * v ((p', q'), e) := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, one_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The conditional vector `c η ⊕ ϕ` on `(K_A ⊕ L_A) ⊗ (K_B ⊕ L_B) ⊗ H_E`. -/
def zvec {kA lA kB lB : ℕ} {ιE : Type} (c : ℂ) (η : (Fin kA × Fin kB) × ιE → ℂ)
    (ϕ : (Fin lA × Fin lB) × ιE → ℂ) : ((Fin kA ⊕ Fin lA) × (Fin kB ⊕ Fin lB)) × ιE → ℂ
  | ((Sum.inl p, Sum.inl q), e) => c * η ((p, q), e)
  | ((Sum.inr p, Sum.inr q), e) => ϕ ((p, q), e)
  | _ => 0

variable {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]

theorem pc_star {k l : ℕ} (w : Fin 4 → ℝ) (r : Fin k ⊕ Fin l) (p : (Fin 4 × Fin k) ⊕ Fin l) :
    star (pairCoord (k := k) (l := l) w r p) = pairCoord (k := k) (l := l) w r p := by
  rcases r with a | l1 <;> rcases p with ⟨i, b⟩ | l2 <;> simp only [pairCoord, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, Matrix.zero_apply,
    one_apply, star_zero]
  · split_ifs <;> simp [Complex.conj_ofReal]
  · split_ifs <;> simp

theorem pairCoord_mul_conj {k l : ℕ} (w : Fin 4 → ℝ) (hw : ∑ i, w i * w i = 1) :
    pairCoord (k := k) (l := l) w * (pairCoord (k := k) (l := l) w)ᴴ = 1 := by
  ext r r'
  simp only [mul_apply, conjTranspose_apply, pc_star]
  rcases r with a | l1 <;> rcases r' with b | l2 <;>
    simp only [pairCoord, Fintype.sum_sum_type, Fintype.sum_prod_type, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, Matrix.zero_apply,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, one_apply, ite_mul, mul_ite,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, mul_one]
  case inl.inl =>
    by_cases h : a = b
    · subst h
      have : ∑ x : Fin 4, ((w x : ℂ) * (w x : ℂ)) = ((∑ i, w i * w i : ℝ) : ℂ) := by push_cast; rfl
      simp only [if_true, this, hw]; simp
    · simp [h, Ne.symm h]

theorem conj_pairCoord_mul {k l : ℕ} (w : Fin 4 → ℝ) :
    (pairCoord (k := k) (l := l) w)ᴴ * pairCoord (k := k) (l := l) w =
      Matrix.fromBlocks ((Matrix.of fun i j => ((w i * w j : ℝ) : ℂ)) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))
        0 0 1 := by
  ext p p'
  simp only [mul_apply, conjTranspose_apply, pc_star]
  rcases p with ⟨i, a⟩ | l1 <;> rcases p' with ⟨j, b⟩ | l2 <;>
    simp only [pairCoord, Fintype.sum_sum_type, Fintype.sum_prod_type, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, Matrix.zero_apply,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, one_apply, ite_mul, mul_ite,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, kroneckerMap_apply,
      mul_one]
  case inl.inl =>
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]
  case inr.inr =>
    by_cases h : l1 = l2
    · subst h; simp
    · simp [h, Ne.symm h]

theorem pcz (w v : Fin 4 → ℝ) (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ) :
    ((pairCoord (k := kA) (l := lA) w ⊗ₖ pairCoord (k := kB) (l := lB) v) ⊗ₖ
        (1 : Matrix ιE ιE ℂ)) *ᵥ c3vec η ϕ = zvec (∑ i, ((w i * v i : ℝ) : ℂ)) η ϕ := by
  funext ⟨⟨p, q⟩, e⟩
  rw [kron3_apply]
  rcases p with a | l <;> rcases q with b | l'
  · simp only [pairCoord, Fintype.sum_sum_type, Fintype.sum_prod_type, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, of_apply, Matrix.zero_apply, zero_mul, mul_zero, c3vec, zvec,
      Finset.sum_const_zero, add_zero, ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Finset.sum_ite_irrel]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    push_cast; ring
  · simp [pairCoord, Fintype.sum_sum_type, c3vec, zvec]
  · simp [pairCoord, Fintype.sum_sum_type, c3vec, zvec]
  · simp [pairCoord, Fintype.sum_sum_type, c3vec, zvec, one_apply]

end PairCoord

section PairFacts

variable {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]

theorem conj_pc_eq {k l : ℕ} (w : Fin 4 → ℝ) (X : Matrix (Fin 5) (Fin 5) ℂ)
    (h4 : ∀ i j : Fin 4, X i.castSucc j.castSucc = ((w i * w j : ℝ) : ℂ)) (h44 : X 4 4 = 1) :
    (pairCoord (k := k) (l := l) w)ᴴ * pairCoord (k := k) (l := l) w = blockOf X := by
  rw [conj_pairCoord_mul]
  unfold blockOf
  rw [h44, one_smul]
  congr 2
  ext i j; simp [h4]

theorem unit_e40 : ∑ i, e4 0 i * e4 0 i = 1 := by simp [e4, Fin.sum_univ_four]
theorem unit_e42 : ∑ i, e4 2 i * e4 2 i = 1 := by simp [e4, Fin.sum_univ_four]
theorem unit_hv : ∑ i, hv i * hv i = 1 := by
  rw [Fin.sum_univ_four]
  show (-1 / 2 : ℝ) * (-1 / 2) + 1 / 2 * (1 / 2) + -1 / 2 * (-1 / 2) + -1 / 2 * (-1 / 2) = 1
  norm_num
theorem unit_kv : ∑ i, kv i * kv i = 1 := by
  rw [Fin.sum_univ_four]
  show (1 / 2 : ℝ) * (1 / 2) + 1 / 2 * (1 / 2) + -1 / 2 * (-1 / 2) + -1 / 2 * (-1 / 2) = 1
  norm_num

theorem PiA2 {k l : ℕ} : (pairCoord (k := k) (l := l) (e4 0))ᴴ * pairCoord (k := k) (l := l) (e4 0) =
    coordProj 0 + coordProj 4 := by
  rw [coordProj_eq, coordProj_eq, ← blockOf_add]
  apply conj_pc_eq
  · intro i j; fin_cases i <;> fin_cases j <;> simp [e4, Matrix.single_apply, Pi.single_apply]
  · simp [Matrix.single_apply]

theorem PiA3 {k l : ℕ} : (pairCoord (k := k) (l := l) (e4 2))ᴴ * pairCoord (k := k) (l := l) (e4 2) =
    coordProj 2 + coordProj 4 := by
  rw [coordProj_eq, coordProj_eq, ← blockOf_add]
  apply conj_pc_eq
  · intro i j; fin_cases i <;> fin_cases j <;> simp [e4, Matrix.single_apply, Pi.single_apply]
  · simp [Matrix.single_apply]

theorem HZ_sub : ∀ i j : Fin 4, HZ i.castSucc j.castSucc = hZ i.castSucc * hZ j.castSucc := by decide
theorem KZ_sub : ∀ i j : Fin 4, KZ i.castSucc j.castSucc = kZ i.castSucc * kZ j.castSucc := by decide
theorem hv_hZ : ∀ i : Fin 4, (hv i : ℝ) = (hZ i.castSucc : ℝ) / 2 := by
  intro i; fin_cases i
  · show (-1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) / 2; norm_num
  · show (1 / 2 : ℝ) = ((1 : ℤ) : ℝ) / 2; norm_num
  · show (-1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) / 2; norm_num
  · show (-1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) / 2; norm_num
theorem kv_kZ : ∀ i : Fin 4, (kv i : ℝ) = (kZ i.castSucc : ℝ) / 2 := by
  intro i; fin_cases i
  · show (1 / 2 : ℝ) = ((1 : ℤ) : ℝ) / 2; norm_num
  · show (1 / 2 : ℝ) = ((1 : ℤ) : ℝ) / 2; norm_num
  · show (-1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) / 2; norm_num
  · show (-1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) / 2; norm_num
theorem HZ44 : HZ 4 4 = 4 := by decide
theorem KZ44 : KZ 4 4 = 4 := by decide

theorem PiB1 {k l : ℕ} : (pairCoord (k := k) (l := l) hv)ᴴ * pairCoord (k := k) (l := l) hv = blockOf HH := by
  apply conj_pc_eq
  · intro i j
    simp only [HH, Matrix.smul_apply, map_apply, smul_eq_mul, HZ_sub, hv_hZ]
    push_cast; ring
  · simp only [HH, Matrix.smul_apply, map_apply, smul_eq_mul, HZ44]; norm_num

theorem PiB2 {k l : ℕ} : (pairCoord (k := k) (l := l) kv)ᴴ * pairCoord (k := k) (l := l) kv = blockOf KK := by
  apply conj_pc_eq
  · intro i j
    simp only [KK, Matrix.smul_apply, map_apply, smul_eq_mul, KZ_sub, kv_kZ]
    push_cast; ring
  · simp only [KK, Matrix.smul_apply, map_apply, smul_eq_mul, KZ44]; norm_num

end PairFacts

section ZFaith

variable {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]

theorem omegaL_A (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ) (c : ℂ) (hc : c ≠ 0)
    (r : Fin kA ⊕ Fin lA) (j : Fin 4) (κ : Fin kB) (e : ιE) :
    (pairCoord (k := kA) (l := lA) (e4 0) *ᵥ fun p' => c3vec η ϕ ((p', Sum.inl (j, κ)), e)) r =
      (if j = 0 then c⁻¹ else 0) * zvec c η ϕ ((r, Sum.inl κ), e) := by
  simp only [mulVec, dotProduct]
  rcases r with a | l
  · simp only [pairCoord, Fintype.sum_sum_type, Fintype.sum_prod_type, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, of_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      c3vec, zvec, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    fin_cases j <;> simp [e4, hc]
  · simp [pairCoord, Fintype.sum_sum_type, c3vec, zvec]

theorem omegaR_A (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ) (c : ℂ)
    (r : Fin kA ⊕ Fin lA) (l' : Fin lB) (e : ιE) :
    (pairCoord (k := kA) (l := lA) (e4 0) *ᵥ fun p' => c3vec η ϕ ((p', Sum.inr l'), e)) r =
      zvec c η ϕ ((r, Sum.inr l'), e) := by
  simp only [mulVec, dotProduct]
  rcases r with a | l
  · simp [pairCoord, Fintype.sum_sum_type, c3vec, zvec]
  · simp [pairCoord, Fintype.sum_sum_type, c3vec, zvec, one_apply]

theorem omegaL_B (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ) (c : ℂ) (hc : c ≠ 0)
    (r : Fin kB ⊕ Fin lB) (j : Fin 4) (κ : Fin kA) (e : ιE) :
    (pairCoord (k := kB) (l := lB) (e4 0) *ᵥ fun q' => c3vec η ϕ ((Sum.inl (j, κ), q'), e)) r =
      (if j = 0 then c⁻¹ else 0) * zvec c η ϕ ((Sum.inl κ, r), e) := by
  simp only [mulVec, dotProduct]
  rcases r with a | l
  · simp only [pairCoord, Fintype.sum_sum_type, Fintype.sum_prod_type, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, of_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      c3vec, zvec, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    fin_cases j <;> simp [e4, hc, eq_comm]
  · simp [pairCoord, Fintype.sum_sum_type, c3vec, zvec]

theorem omegaR_B (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ) (c : ℂ)
    (r : Fin kB ⊕ Fin lB) (l' : Fin lA) (e : ιE) :
    (pairCoord (k := kB) (l := lB) (e4 0) *ᵥ fun q' => c3vec η ϕ ((Sum.inr l', q'), e)) r =
      zvec c η ϕ ((Sum.inr l', r), e) := by
  simp only [mulVec, dotProduct]
  rcases r with a | l
  · simp [pairCoord, Fintype.sum_sum_type, c3vec, zvec]
  · simp [pairCoord, Fintype.sum_sum_type, c3vec, zvec, one_apply]

end ZFaith

section ZFaith2

variable {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {At : Fin 4 → Fin 5 → Matrix (XS kA lA) (XS kA lA) ℂ}
  {Bt : Fin 3 → Fin 5 → Matrix (XS kB lB) (XS kB lB) ℂ}
  {η : (Fin kA × Fin kB) × ιE → ℂ} {ϕ : (Fin lA × Fin lB) × ιE → ℂ}

/-- The conditional vector `c η ⊕ ϕ` is faithful for Alice. -/
theorem zfaithA (H : CoordHyp At Bt η ϕ) (c : ℂ) (hc : c ≠ 0)
    (Y : Matrix (Fin kA ⊕ Fin lA) (Fin kA ⊕ Fin lA) ℂ)
    (h : (aliceOp Y : Matrix (((Fin kA ⊕ Fin lA) × (Fin kB ⊕ Fin lB)) × ιE) _ ℂ) *ᵥ
      zvec c η ϕ = 0) : Y = 0 := by
  set pc := pairCoord (k := kA) (l := lA) (e4 0) with hpc
  have hX : pcᴴ * Y * pc = 0 := by
    apply H.faithA
    funext ⟨⟨p, q⟩, e⟩
    rw [aliceOp_apply, Pi.zero_apply]
    show ((pcᴴ * Y * pc) *ᵥ (fun p' => c3vec η ϕ ((p', q), e))) p = 0
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    rcases q with ⟨j, κ⟩ | l'
    · have h1 : pc *ᵥ (fun p' => c3vec η ϕ ((p', Sum.inl (j, κ)), e)) =
          (if j = 0 then c⁻¹ else 0) • (fun r => zvec c η ϕ ((r, Sum.inl κ), e)) := by
        funext r; rw [hpc, omegaL_A η ϕ c hc]; rfl
      have h2 : Y *ᵥ (fun r => zvec c η ϕ ((r, Sum.inl κ), e)) = 0 := by
        funext r
        have := congrFun h ((r, Sum.inl κ), e)
        rw [aliceOp_apply] at this
        exact this
      rw [h1, mulVec_smul, h2, smul_zero, mulVec_zero, Pi.zero_apply]
    · have h1 : pc *ᵥ (fun p' => c3vec η ϕ ((p', Sum.inr l'), e)) =
          (fun r => zvec c η ϕ ((r, Sum.inr l'), e)) := by
        funext r; rw [hpc, omegaR_A η ϕ c]
      have h2 : Y *ᵥ (fun r => zvec c η ϕ ((r, Sum.inr l'), e)) = 0 := by
        funext r
        have := congrFun h ((r, Sum.inr l'), e)
        rw [aliceOp_apply] at this
        exact this
      rw [h1, h2, mulVec_zero, Pi.zero_apply]
  have hpp : pc * pcᴴ = 1 := pairCoord_mul_conj _ unit_e40
  calc Y = (pc * pcᴴ) * Y * (pc * pcᴴ) := by rw [hpp, Matrix.one_mul, Matrix.mul_one]
    _ = pc * (pcᴴ * Y * pc) * pcᴴ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hX, Matrix.mul_zero, Matrix.zero_mul]

/-- The conditional vector `c η ⊕ ϕ` is faithful for Bob. -/
theorem zfaithB (H : CoordHyp At Bt η ϕ) (c : ℂ) (hc : c ≠ 0)
    (Y : Matrix (Fin kB ⊕ Fin lB) (Fin kB ⊕ Fin lB) ℂ)
    (h : (bobOp Y : Matrix (((Fin kA ⊕ Fin lA) × (Fin kB ⊕ Fin lB)) × ιE) _ ℂ) *ᵥ
      zvec c η ϕ = 0) : Y = 0 := by
  set pc := pairCoord (k := kB) (l := lB) (e4 0) with hpc
  have hX : pcᴴ * Y * pc = 0 := by
    apply H.faithB
    funext ⟨⟨p, q⟩, e⟩
    rw [bobOp_apply, Pi.zero_apply]
    show ((pcᴴ * Y * pc) *ᵥ (fun q' => c3vec η ϕ ((p, q'), e))) q = 0
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    rcases p with ⟨j, κ⟩ | l'
    · have h1 : pc *ᵥ (fun q' => c3vec η ϕ ((Sum.inl (j, κ), q'), e)) =
          (if j = 0 then c⁻¹ else 0) • (fun r => zvec c η ϕ ((Sum.inl κ, r), e)) := by
        funext r; rw [hpc, omegaL_B η ϕ c hc]; rfl
      have h2 : Y *ᵥ (fun r => zvec c η ϕ ((Sum.inl κ, r), e)) = 0 := by
        funext r
        have := congrFun h ((Sum.inl κ, r), e)
        rw [bobOp_apply] at this
        exact this
      rw [h1, mulVec_smul, h2, smul_zero, mulVec_zero, Pi.zero_apply]
    · have h1 : pc *ᵥ (fun q' => c3vec η ϕ ((Sum.inr l', q'), e)) =
          (fun r => zvec c η ϕ ((Sum.inr l', r), e)) := by
        funext r; rw [hpc, omegaR_B η ϕ c]
      have h2 : Y *ᵥ (fun r => zvec c η ϕ ((Sum.inr l', r), e)) = 0 := by
        funext r
        have := congrFun h ((Sum.inr l', r), e)
        rw [bobOp_apply] at this
        exact this
      rw [h1, h2, mulVec_zero, Pi.zero_apply]
  have hpp : pc * pcᴴ = 1 := pairCoord_mul_conj _ unit_e40
  calc Y = (pc * pcᴴ) * Y * (pc * pcᴴ) := by rw [hpp, Matrix.one_mul, Matrix.mul_one]
    _ = pc * (pcᴴ * Y * pc) * pcᴴ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hX, Matrix.mul_zero, Matrix.zero_mul]

end ZFaith2

section Binary

variable {P Q ιE : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  [Fintype ιE] [DecidableEq ιE]

/-- Equal (or, after complementing, opposite) binary outcomes on `z`. -/
theorem binary (z : (P × Q) × ιE → ℂ) (E1 E2 : Matrix P P ℂ) (F1 F2 : Matrix Q Q ℂ)
    (hE : E1 + E2 = 1) (hF : F1 + F2 = 1)
    (h12 : (jointOp E1 F2 : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z = 0)
    (h21 : (jointOp E2 F1 : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z = 0) :
    (aliceOp (E1 - E2) : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z = bobOp (F1 - F2) *ᵥ z ∧
    (aliceOp (E1 * E2) : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z = 0 ∧
    (bobOp (F1 * F2) : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z = 0 := by
  have a1 : (aliceOp E1 : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z = bobOp F1 *ᵥ z := by
    have e1 : (aliceOp E1 : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z =
        jointOp E1 F1 *ᵥ z + jointOp E1 F2 *ᵥ z := by
      rw [← aliceOp_bobOp, ← aliceOp_bobOp, ← add_mulVec, ← Matrix.mul_add, ← bobOp_add, hF,
        bobOp_one, Matrix.mul_one]
    have e2 : (bobOp F1 : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z =
        jointOp E1 F1 *ᵥ z + jointOp E2 F1 *ᵥ z := by
      rw [← bobOp_aliceOp, ← bobOp_aliceOp, ← add_mulVec, ← Matrix.mul_add, ← aliceOp_add, hE,
        aliceOp_one, Matrix.mul_one]
    rw [e1, e2, h12, h21]
  have a2 : (aliceOp E2 : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z = bobOp F2 *ᵥ z := by
    have e1 : (aliceOp E2 : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z =
        jointOp E2 F1 *ᵥ z + jointOp E2 F2 *ᵥ z := by
      rw [← aliceOp_bobOp, ← aliceOp_bobOp, ← add_mulVec, ← Matrix.mul_add, ← bobOp_add, hF,
        bobOp_one, Matrix.mul_one]
    have e2 : (bobOp F2 : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z =
        jointOp E1 F2 *ᵥ z + jointOp E2 F2 *ᵥ z := by
      rw [← bobOp_aliceOp, ← bobOp_aliceOp, ← add_mulVec, ← Matrix.mul_add, ← aliceOp_add, hE,
        aliceOp_one, Matrix.mul_one]
    rw [e1, e2, h12, h21]
  refine ⟨?_, ?_, ?_⟩
  · rw [aliceOp_sub, bobOp_sub, sub_mulVec, sub_mulVec, a1, a2]
  · rw [aliceOp_mul, ← mulVec_mulVec, a2, mulVec_mulVec, aliceOp_bobOp, h12]
  · rw [bobOp_mul, ← mulVec_mulVec, ← a2, mulVec_mulVec, bobOp_aliceOp, h21]

end Binary

theorem restrict_zero {A A' B B' ιE : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] [Fintype ιE] [DecidableEq ιE]
    (pa : Matrix A' A ℂ) (pb : Matrix B' B ℂ) (X : Matrix A A ℂ) (Y : Matrix B B ℂ)
    (hX : X * (paᴴ * pa) = X) (hY : Y * (pbᴴ * pb) = Y) (v : (A × B) × ιE → ℂ) :
    (jointOp (pa * X * paᴴ) (pb * Y * pbᴴ) : Matrix ((A' × B') × ιE) _ ℂ) *ᵥ
        (((pa ⊗ₖ pb) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ v) =
      ((pa ⊗ₖ pb) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ ((jointOp X Y : Matrix ((A × B) × ιE) _ ℂ) *ᵥ v) := by
  rw [mulVec_mulVec, mulVec_mulVec]
  congr 1
  unfold jointOp
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
  congr 1
  · congr 1
    · rw [Matrix.mul_assoc, Matrix.mul_assoc pa X, hX]
    · rw [Matrix.mul_assoc, Matrix.mul_assoc pb Y, hY]

theorem c21 : ∑ i, ((e4 0 i * hv i : ℝ) : ℂ) = -1 / 2 := by
  rw [Fin.sum_univ_four]
  show (((1 : ℝ) * (-1 / 2) : ℝ) : ℂ) + ((0 * (1 / 2) : ℝ) : ℂ) + ((0 * (-1 / 2) : ℝ) : ℂ) +
    ((0 * (-1 / 2) : ℝ) : ℂ) = -1 / 2
  push_cast; ring
theorem c31 : ∑ i, ((e4 2 i * hv i : ℝ) : ℂ) = -1 / 2 := by
  rw [Fin.sum_univ_four]
  show (((0 : ℝ) * (-1 / 2) : ℝ) : ℂ) + ((0 * (1 / 2) : ℝ) : ℂ) + ((1 * (-1 / 2) : ℝ) : ℂ) +
    ((0 * (-1 / 2) : ℝ) : ℂ) = -1 / 2
  push_cast; ring
theorem c22 : ∑ i, ((e4 0 i * kv i : ℝ) : ℂ) = 1 / 2 := by
  rw [Fin.sum_univ_four]
  show (((1 : ℝ) * (1 / 2) : ℝ) : ℂ) + ((0 * (1 / 2) : ℝ) : ℂ) + ((0 * (-1 / 2) : ℝ) : ℂ) +
    ((0 * (-1 / 2) : ℝ) : ℂ) = 1 / 2
  push_cast; ring
theorem c32 : ∑ i, ((e4 2 i * kv i : ℝ) : ℂ) = -1 / 2 := by
  rw [Fin.sum_univ_four]
  show (((0 : ℝ) * (1 / 2) : ℝ) : ℂ) + ((0 * (1 / 2) : ℝ) : ℂ) + ((1 * (-1 / 2) : ℝ) : ℂ) +
    ((0 * (-1 / 2) : ℝ) : ℂ) = -1 / 2
  push_cast; ring

/-! ### Algebraic helpers for the binary differences -/

theorem refl_of_proj {n : Type} [Fintype n] [DecidableEq n] (E1 E2 : Matrix n n ℂ)
    (h1 : E1 + E2 = 1) (h2 : E1 * E2 = 0) : (E1 - E2) * (E1 - E2) = 1 := by
  have hE2 : E2 = 1 - E1 := by rw [← h1]; abel
  subst hE2
  have hsq : E1 * E1 = E1 := by
    have := h2; rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at this; exact this.symm
  simp only [sub_mul, mul_sub, Matrix.mul_one, Matrix.one_mul, hsq]
  abel

/-- `J = (−I_K) ⊕ I_L`. -/
def Jm (k l : ℕ) : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ := Matrix.fromBlocks (-1) 0 0 1

theorem block_form {k l : ℕ} (R : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ)
    (hJ : R * Jm k l + Jm k l * R = 0) (hH : Rᴴ = R) (hR : R * R = 1) :
    ∃ U : Matrix (Fin k) (Fin l) ℂ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ R = swapBlock U := by
  rw [← fromBlocks_toBlocks R] at hJ hH hR ⊢
  set A := R.toBlocks₁₁
  set B := R.toBlocks₁₂
  set C := R.toBlocks₂₁
  set D := R.toBlocks₂₂
  unfold Jm at hJ
  rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add, ← fromBlocks_zero,
    fromBlocks_inj] at hJ
  simp only [Matrix.mul_neg, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul,
    Matrix.one_mul, Matrix.zero_mul] at hJ
  obtain ⟨hA, -, -, hD⟩ := hJ
  have hA0 : A = 0 := by
    have : (2 : ℂ) • A = 0 := by rw [two_smul, ← neg_neg (A + A), neg_add, hA, neg_zero]
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have hD0 : D = 0 := by
    have : (2 : ℂ) • D = 0 := by rw [two_smul]; exact hD
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  rw [fromBlocks_conjTranspose, fromBlocks_inj] at hH
  have hC : C = Bᴴ := hH.2.2.1.symm
  rw [hA0, hD0, hC] at hR
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at hR
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero] at hR
  refine ⟨B, hR.1, hR.2.2.2, ?_⟩
  rw [hA0, hD0, hC]
  rfl

section JAct

variable {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]

theorem JA_zvec (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ) :
    (aliceOp (Jm kA lA) : Matrix (((Fin kA ⊕ Fin lA) × (Fin kB ⊕ Fin lB)) × ιE) _ ℂ) *ᵥ
      zvec (1 / 2) η ϕ = zvec (-1 / 2) η ϕ := by
  funext ⟨⟨p, q⟩, e⟩
  rw [aliceOp_apply]
  rcases p with a | l <;> rcases q with b | l' <;>
    simp [Jm, Fintype.sum_sum_type, zvec, one_apply] <;> ring

theorem JB_zvec (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ) :
    (bobOp (Jm kB lB) : Matrix (((Fin kA ⊕ Fin lA) × (Fin kB ⊕ Fin lB)) × ιE) _ ℂ) *ᵥ
      zvec (1 / 2) η ϕ = zvec (-1 / 2) η ϕ := by
  funext ⟨⟨p, q⟩, e⟩
  rw [bobOp_apply]
  rcases p with a | l <;> rcases q with b | l' <;>
    simp [Jm, Fintype.sum_sum_type, zvec, one_apply] <;> ring

end JAct

/-- A Hermitian operator supported in a Hermitian `Π = p†p` with `pp† = 1` is `p†(pXp†)p`. -/
theorem unproject {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (p : Matrix m n ℂ) (X : Matrix n n ℂ) (hX : Xᴴ = X) (hs : X * (pᴴ * p) = X) :
    pᴴ * (p * X * pᴴ) * p = X := by
  have hs' : (pᴴ * p) * X = X := by
    have := congrArg conjTranspose hs
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hX] at this
  calc pᴴ * (p * X * pᴴ) * p = (pᴴ * p) * X * (pᴴ * p) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [hs', hs]

/-! ### The coordinate form of Lemma C.2 -/

section Main

variable {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {At : Fin 4 → Fin 5 → Matrix (XS kA lA) (XS kA lA) ℂ}
  {Bt : Fin 3 → Fin 5 → Matrix (XS kB lB) (XS kB lB) ℂ}
  {η : (Fin kA × Fin kB) × ιE → ℂ} {ϕ : (Fin lA × Fin lB) × ιE → ℂ}

theorem restr_sum {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (p : Matrix m n ℂ) (hp : p * pᴴ = 1) (X Y : Matrix n n ℂ) (hXY : X + Y = pᴴ * p) :
    p * X * pᴴ + p * Y * pᴴ = 1 := by
  rw [← Matrix.add_mul, ← Matrix.mul_add, hXY, ← Matrix.mul_assoc, hp, Matrix.one_mul, hp]

theorem restr_herm {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (p : Matrix m n ℂ) (X : Matrix n n ℂ) (hX : Xᴴ = X) : (p * X * pᴴ)ᴴ = p * X * pᴴ := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hX, Matrix.mul_assoc]

theorem coord_main (H : CoordHyp At Bt η ϕ) :
    ∃ (UA : Matrix (Fin kA) (Fin lA) ℂ) (UB : Matrix (Fin kB) (Fin lB) ℂ),
      UA * UAᴴ = 1 ∧ UAᴴ * UA = 1 ∧ UB * UBᴴ = 1 ∧ UBᴴ * UB = 1 ∧
      ((UA ⊗ₖ (-UB)) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ ϕ = (1 / 2 : ℂ) • η ∧
      At 2 3 - At 2 2 = (pairCoord (k := kA) (l := lA) (e4 0))ᴴ * swapBlock UA *
        pairCoord (k := kA) (l := lA) (e4 0) ∧
      At 3 3 - At 3 2 = (pairCoord (k := kA) (l := lA) (e4 2))ᴴ * swapBlock UA *
        pairCoord (k := kA) (l := lA) (e4 2) ∧
      Bt 1 3 - Bt 1 2 = (pairCoord (k := kB) (l := lB) hv)ᴴ * swapBlock UB *
        pairCoord (k := kB) (l := lB) hv ∧
      Bt 2 3 - Bt 2 2 = (pairCoord (k := kB) (l := lB) kv)ᴴ * swapBlock UB *
        pairCoord (k := kB) (l := lB) kv := by
  set pA2 := pairCoord (k := kA) (l := lA) (e4 0) with hpA2
  set pA3 := pairCoord (k := kA) (l := lA) (e4 2) with hpA3
  set pB1 := pairCoord (k := kB) (l := lB) hv with hpB1
  set pB2 := pairCoord (k := kB) (l := lB) kv with hpB2
  have uA2 : pA2 * pA2ᴴ = 1 := pairCoord_mul_conj _ unit_e40
  have uA3 : pA3 * pA3ᴴ = 1 := pairCoord_mul_conj _ unit_e42
  have uB1 : pB1 * pB1ᴴ = 1 := pairCoord_mul_conj _ unit_hv
  have uB2 : pB2 * pB2ᴴ = 1 := pairCoord_mul_conj _ unit_kv
  have PA2 : pA2ᴴ * pA2 = coordProj 0 + coordProj 4 := PiA2
  have PA3 : pA3ᴴ * pA3 = coordProj 2 + coordProj 4 := PiA3
  have PB1 : pB1ᴴ * pB1 = blockOf HH := PiB1
  have PB2 : pB2ᴴ * pB2 = blockOf KK := PiB2
  obtain ⟨s22, s23, sum2⟩ := pairA2 H
  obtain ⟨s32, s33, sum3⟩ := pairA3 H
  obtain ⟨t12, t13, sumB1⟩ := pairB1 H
  obtain ⟨t22, t23, sumB2⟩ := pairB2 H
  rw [← PA2] at s22 s23 sum2
  rw [← PA3] at s32 s33 sum3
  rw [← PB1] at t12 t13 sumB1
  rw [← PB2] at t22 t23 sumB2
  -- restricted effects
  set E22 := pA2 * At 2 2 * pA2ᴴ
  set E23 := pA2 * At 2 3 * pA2ᴴ
  set E32 := pA3 * At 3 2 * pA3ᴴ
  set E33 := pA3 * At 3 3 * pA3ᴴ
  set F12 := pB1 * Bt 1 2 * pB1ᴴ
  set F13 := pB1 * Bt 1 3 * pB1ᴴ
  set F22 := pB2 * Bt 2 2 * pB2ᴴ
  set F23 := pB2 * Bt 2 3 * pB2ᴴ
  have hE2 : E23 + E22 = 1 := restr_sum pA2 uA2 _ _ (by rw [add_comm]; exact sum2)
  have hE3 : E33 + E32 = 1 := restr_sum pA3 uA3 _ _ (by rw [add_comm]; exact sum3)
  have hF1 : F13 + F12 = 1 := restr_sum pB1 uB1 _ _ (by rw [add_comm]; exact sumB1)
  have hF2 : F23 + F22 = 1 := restr_sum pB2 uB2 _ _ (by rw [add_comm]; exact sumB2)
  have hF2' : F22 + F23 = 1 := restr_sum pB2 uB2 _ _ sumB2
  -- conditional vectors
  have z21 : ((pA2 ⊗ₖ pB1) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ c3vec η ϕ = zvec (-1 / 2) η ϕ := by
    rw [pcz, c21]
  have z31 : ((pA3 ⊗ₖ pB1) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ c3vec η ϕ = zvec (-1 / 2) η ϕ := by
    rw [pcz, c31]
  have z22 : ((pA2 ⊗ₖ pB2) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ c3vec η ϕ = zvec (1 / 2) η ϕ := by
    rw [pcz, c22]
  have z32 : ((pA3 ⊗ₖ pB2) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ c3vec η ϕ = zvec (-1 / 2) η ϕ := by
    rw [pcz, c32]
  -- zero conditions on the conditional vectors
  have Z : ∀ (x : Fin 4) (y : Fin 3) (a b : Fin 5) {A' B' : Type} [Fintype A'] [DecidableEq A']
      [Fintype B'] [DecidableEq B'] (pa : Matrix A' (XS kA lA) ℂ) (pb : Matrix B' (XS kB lB) ℂ),
      At x a * (paᴴ * pa) = At x a → Bt y b * (pbᴴ * pb) = Bt y b → rawZ x y a b = 0 →
      (jointOp (pa * At x a * paᴴ) (pb * Bt y b * pbᴴ) : Matrix ((A' × B') × ιE) _ ℂ) *ᵥ
        (((pa ⊗ₖ pb) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ c3vec η ϕ) = 0 := by
    intro x y a b A' B' _ _ _ _ pa pb ha hb hr
    rw [restrict_zero pa pb _ _ ha hb, H.zero x y a b (lose hr), mulVec_zero]
  have b21 := binary (zvec (-1 / 2) η ϕ) E23 E22 F13 F12 hE2 hF1
    (by rw [← z21]; exact Z 2 1 3 2 pA2 pB1 s23 t12 (by decide))
    (by rw [← z21]; exact Z 2 1 2 3 pA2 pB1 s22 t13 (by decide))
  have b31 := binary (zvec (-1 / 2) η ϕ) E33 E32 F13 F12 hE3 hF1
    (by rw [← z31]; exact Z 3 1 3 2 pA3 pB1 s33 t12 (by decide))
    (by rw [← z31]; exact Z 3 1 2 3 pA3 pB1 s32 t13 (by decide))
  have b22 := binary (zvec (1 / 2) η ϕ) E23 E22 F22 F23 hE2 hF2'
    (by rw [← z22]; exact Z 2 2 3 3 pA2 pB2 s23 t23 (by decide))
    (by rw [← z22]; exact Z 2 2 2 2 pA2 pB2 s22 t22 (by decide))
  have b32 := binary (zvec (-1 / 2) η ϕ) E33 E32 F23 F22 hE3 hF2
    (by rw [← z32]; exact Z 3 2 3 2 pA3 pB2 s33 t22 (by decide))
    (by rw [← z32]; exact Z 3 2 2 3 pA3 pB2 s32 t23 (by decide))
  have hm : (-1 / 2 : ℂ) ≠ 0 := by norm_num
  have hp : (1 / 2 : ℂ) ≠ 0 := by norm_num
  set R := E23 - E22 with hR
  set R' := E33 - E32 with hR'
  set C := F13 - F12 with hC
  set D := F23 - F22 with hD
  have hRR' : R = R' := by
    have := zfaithA H (-1 / 2) hm (R - R') (by rw [aliceOp_sub, sub_mulVec, b21.1, b31.1, sub_self])
    exact sub_eq_zero.mp this
  have hCD : C = D := by
    have := zfaithB H (-1 / 2) hm (C - D) (by rw [bobOp_sub, sub_mulVec, ← b31.1, b32.1, sub_self])
    exact sub_eq_zero.mp this
  -- reflections
  have hRsq : R * R = 1 := refl_of_proj _ _ hE2 (zfaithA H (-1 / 2) hm _ b21.2.1)
  have hCsq : C * C = 1 := refl_of_proj _ _ hF1 (zfaithB H (-1 / 2) hm _ b21.2.2)
  have hRH : Rᴴ = R := by
    rw [hR, conjTranspose_sub, restr_herm _ _ (H.herA 2 3), restr_herm _ _ (H.herA 2 2)]
  have hCH : Cᴴ = C := by
    rw [hC, conjTranspose_sub, restr_herm _ _ (H.herB 1 3), restr_herm _ _ (H.herB 1 2)]
  -- anticommutation with J
  have hb22 : (aliceOp R : Matrix (((Fin kA ⊕ Fin lA) × (Fin kB ⊕ Fin lB)) × ιE) _ ℂ) *ᵥ
      zvec (1 / 2) η ϕ = -((bobOp C : Matrix (((Fin kA ⊕ Fin lA) × (Fin kB ⊕ Fin lB)) × ιE) _ ℂ) *ᵥ
      zvec (1 / 2) η ϕ) := by
    rw [b22.1, bobOp_sub, sub_mulVec, ← neg_sub, ← sub_mulVec, ← bobOp_sub, ← hD, ← hCD]
  have hJA : R * Jm kA lA + Jm kA lA * R = 0 := by
    apply zfaithA H (1 / 2) hp
    rw [aliceOp_add, add_mulVec, aliceOp_mul, aliceOp_mul, ← mulVec_mulVec, ← mulVec_mulVec,
      JA_zvec, b21.1, hb22, ← JA_zvec η ϕ, mulVec_mulVec, bobOp_aliceOp, ← aliceOp_bobOp,
      ← mulVec_mulVec, mulVec_neg, add_neg_cancel]
  have hJB : C * Jm kB lB + Jm kB lB * C = 0 := by
    apply zfaithB H (1 / 2) hp
    rw [bobOp_add, add_mulVec, bobOp_mul, bobOp_mul, ← mulVec_mulVec, ← mulVec_mulVec,
      JB_zvec, ← b21.1, ← JB_zvec η ϕ, mulVec_mulVec, aliceOp_bobOp, ← bobOp_aliceOp,
      ← mulVec_mulVec, hb22, mulVec_neg, neg_add_cancel]
  obtain ⟨UA, hUA1, hUA2, hRU⟩ := block_form R hJA hRH hRsq
  obtain ⟨UB, hUB1, hUB2, hCU⟩ := block_form C hJB hCH hCsq
  -- the amplitude relation (4.7)
  have h47 : ∀ (κ : Fin kA) (l' : Fin lB) (e : ιE),
      ∑ l, UA κ l * ϕ ((l, l'), e) = ∑ κ', star (UB κ' l') * ((-1 / 2) * η ((κ, κ'), e)) := by
    intro κ l' e
    have := congrFun b21.1 ((Sum.inl κ, Sum.inr l'), e)
    rw [aliceOp_apply, bobOp_apply, hRU, hCU] at this
    simpa [swapBlock, Fintype.sum_sum_type, zvec, conjTranspose_apply] using this
  have hUB1' : ∀ a b : Fin kB, ∑ l', UB a l' * star (UB b l') = if a = b then 1 else 0 := by
    intro a b
    have := congrFun (congrFun hUB1 a) b
    simpa [mul_apply, conjTranspose_apply, one_apply] using this
  refine ⟨UA, UB, hUA1, hUA2, hUB1, hUB2, ?_, ?_, ?_, ?_, ?_⟩
  · funext ⟨⟨κ, κ''⟩, e⟩
    rw [kron3_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ l, ∑ l', UA κ l * (-UB) κ'' l' * ϕ ((l, l'), e)
        = ∑ l', (-UB κ'' l') * ∑ l, UA κ l * ϕ ((l, l'), e) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro l' _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro l _
          simp only [Matrix.neg_apply]; ring
      _ = ∑ l', (-UB κ'' l') * ∑ κ', star (UB κ' l') * ((-1 / 2) * η ((κ, κ'), e)) := by
          simp_rw [h47]
      _ = (1 / 2) * ∑ κ', (∑ l', UB κ'' l' * star (UB κ' l')) * η ((κ, κ'), e) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro κ' _
          try rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro l' _
          ring
      _ = (1 / 2) * η ((κ, κ''), e) := by
          simp_rw [hUB1', ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · have hsupp : (At 2 3 - At 2 2) * (pA2ᴴ * pA2) = At 2 3 - At 2 2 := by
      rw [Matrix.sub_mul, s23, s22]
    have hherm : (At 2 3 - At 2 2)ᴴ = At 2 3 - At 2 2 := by
      rw [conjTranspose_sub, H.herA, H.herA]
    rw [← hRU, hR, show E23 - E22 = pA2 * (At 2 3 - At 2 2) * pA2ᴴ by
      simp only [E23, E22, Matrix.mul_sub, Matrix.sub_mul], unproject pA2 _ hherm hsupp]
  · have hsupp : (At 3 3 - At 3 2) * (pA3ᴴ * pA3) = At 3 3 - At 3 2 := by
      rw [Matrix.sub_mul, s33, s32]
    have hherm : (At 3 3 - At 3 2)ᴴ = At 3 3 - At 3 2 := by
      rw [conjTranspose_sub, H.herA, H.herA]
    rw [← hRU, hRR', hR', show E33 - E32 = pA3 * (At 3 3 - At 3 2) * pA3ᴴ by
      simp only [E33, E32, Matrix.mul_sub, Matrix.sub_mul], unproject pA3 _ hherm hsupp]
  · have hsupp : (Bt 1 3 - Bt 1 2) * (pB1ᴴ * pB1) = Bt 1 3 - Bt 1 2 := by
      rw [Matrix.sub_mul, t13, t12]
    have hherm : (Bt 1 3 - Bt 1 2)ᴴ = Bt 1 3 - Bt 1 2 := by
      rw [conjTranspose_sub, H.herB, H.herB]
    rw [← hCU, hC, show F13 - F12 = pB1 * (Bt 1 3 - Bt 1 2) * pB1ᴴ by
      simp only [F13, F12, Matrix.mul_sub, Matrix.sub_mul], unproject pB1 _ hherm hsupp]
  · have hsupp : (Bt 2 3 - Bt 2 2) * (pB2ᴴ * pB2) = Bt 2 3 - Bt 2 2 := by
      rw [Matrix.sub_mul, t23, t22]
    have hherm : (Bt 2 3 - Bt 2 2)ᴴ = Bt 2 3 - Bt 2 2 := by
      rw [conjTranspose_sub, H.herB, H.herB]
    rw [← hCU, hCD, hD, show F23 - F22 = pB2 * (Bt 2 3 - Bt 2 2) * pB2ᴴ by
      simp only [F23, F22, Matrix.mul_sub, Matrix.sub_mul], unproject pB2 _ hherm hsupp]

end Main

/-! ### Part I: from the strategy to the coordinate hypotheses -/

section PartI

variable {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιE] [DecidableEq ιE]

theorem sum4_perm {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ b, ∑ a, f a b c d := by
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun b _ => Finset.sum_comm)]
  rw [Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => Finset.sum_comm))]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun c _ => Finset.sum_comm)]

theorem sum3_perm {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun b _ => Finset.sum_comm)]

/-- Diagonal of `Z ρ_A Z†` as a sum of squares of `(Z ⊗ I ⊗ I) Ω`. -/
theorem diag_A (Ω : (ιA × ιB) × ιE → ℂ) (Z : Matrix ιA ιA ℂ) (a : ιA) :
    (Z * reducedA (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω))) * Zᴴ) a a =
      ∑ b, ∑ e, ((aliceOp Z : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω) ((a, b), e) *
        star (((aliceOp Z : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω) ((a, b), e)) := by
  simp only [aliceOp_apply, reducedA, WildeQIT.partialTraceRight, mul_apply, of_apply,
    vecMulVec_apply, Pi.star_apply, conjTranspose_apply, star_sum, star_mul', Finset.mul_sum,
    Finset.sum_mul]
  rw [sum4_perm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro e _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a'' _
  apply Finset.sum_congr rfl; intro a' _
  ring

theorem diag_B (Ω : (ιA × ιB) × ιE → ℂ) (Z : Matrix ιB ιB ℂ) (b : ιB) :
    (Z * reducedB (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω))) * Zᴴ) b b =
      ∑ a, ∑ e, ((bobOp Z : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω) ((a, b), e) *
        star (((bobOp Z : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω) ((a, b), e)) := by
  simp only [bobOp_apply, reducedB, WildeQIT.partialTraceLeft, WildeQIT.partialTraceRight,
    mul_apply, of_apply, vecMulVec_apply, Pi.star_apply, conjTranspose_apply, star_sum, star_mul',
    Finset.mul_sum, Finset.sum_mul]
  rw [sum4_perm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro e _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b'' _
  apply Finset.sum_congr rfl; intro b' _
  ring

theorem sum_sq_zero {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℂ)
    (h : ∑ x, ∑ y, f x y * star (f x y) = 0) : ∀ x y, f x y = 0 := by
  have hre : ∑ x, ∑ y, ‖f x y‖ ^ 2 = 0 := by
    have : ((∑ x, ∑ y, ‖f x y‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [← h]; push_cast
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      rw [Complex.star_def, Complex.mul_conj']
    exact_mod_cast this
  intro x y
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
    Finset.sum_nonneg (fun y _ => by positivity))).mp hre x (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => by positivity)).mp h1 y (Finset.mem_univ _)
  simpa using h2

theorem aliceOp_zero_of (Ω : (ιA × ιB) × ιE → ℂ) (Z : Matrix ιA ιA ℂ)
    (hZ : Z * reducedA (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω))) = 0) :
    (aliceOp Z : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω = 0 := by
  funext ⟨⟨a, b⟩, e⟩
  have h := diag_A Ω Z a
  rw [hZ, Matrix.zero_mul, Matrix.zero_apply] at h
  exact sum_sq_zero _ h.symm b e

theorem bobOp_zero_of (Ω : (ιA × ιB) × ιE → ℂ) (Z : Matrix ιB ιB ℂ)
    (hZ : Z * reducedB (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω))) = 0) :
    (bobOp Z : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω = 0 := by
  funext ⟨⟨a, b⟩, e⟩
  have h := diag_B Ω Z b
  rw [hZ, Matrix.zero_mul, Matrix.zero_apply] at h
  exact sum_sq_zero _ h.symm a e

theorem mul_reducedA_of (Ω : (ιA × ιB) × ιE → ℂ) (Z : Matrix ιA ιA ℂ)
    (h : (aliceOp Z : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω = 0) :
    Z * reducedA (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω))) = 0 := by
  ext a a''
  simp only [reducedA, WildeQIT.partialTraceRight, mul_apply, of_apply, vecMulVec_apply,
    Pi.star_apply, Matrix.zero_apply, Finset.mul_sum]
  rw [sum3_perm]
  apply Finset.sum_eq_zero; intro b _
  apply Finset.sum_eq_zero; intro e _
  have := congrFun h ((a, b), e)
  rw [aliceOp_apply] at this
  calc ∑ a', Z a a' * (Ω ((a', b), e) * star (Ω ((a'', b), e)))
      = (∑ a', Z a a' * Ω ((a', b), e)) * star (Ω ((a'', b), e)) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a' _; ring
    _ = 0 := by rw [this]; simp

theorem mul_reducedB_of (Ω : (ιA × ιB) × ιE → ℂ) (Z : Matrix ιB ιB ℂ)
    (h : (bobOp Z : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω = 0) :
    Z * reducedB (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω))) = 0 := by
  ext b b''
  simp only [reducedB, WildeQIT.partialTraceLeft, WildeQIT.partialTraceRight, mul_apply, of_apply,
    vecMulVec_apply, Pi.star_apply, Matrix.zero_apply, Finset.mul_sum]
  rw [sum3_perm]
  apply Finset.sum_eq_zero; intro a _
  apply Finset.sum_eq_zero; intro e _
  have := congrFun h ((a, b), e)
  rw [bobOp_apply] at this
  calc ∑ b', Z b b' * (Ω ((a, b'), e) * star (Ω ((a, b''), e)))
      = (∑ b', Z b b' * Ω ((a, b'), e)) * star (Ω ((a, b''), e)) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b' _; ring
    _ = 0 := by rw [this]; simp

end PartI

/-! ### Supports, faithfulness and perfect play -/

theorem trace_partial {P ιE : Type} [Fintype P] [DecidableEq P] [Fintype ιE] [DecidableEq ιE]
    (Ω : P × ιE → ℂ) (X : Matrix P P ℂ) :
    Matrix.trace (WildeQIT.partialTraceRight (Matrix.vecMulVec Ω (star Ω)) * X) =
      star Ω ⬝ᵥ ((X ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ Ω) := by
  unfold WildeQIT.partialTraceRight
  simp only [Matrix.trace, Matrix.diag, mul_apply, of_apply, vecMulVec_apply, dotProduct,
    mulVec, kroneckerMap_apply, one_apply, Pi.star_apply, Fintype.sum_prod_type]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro e _
  apply Finset.sum_congr rfl; intro p' _
  ring


theorem mat_ext_mulVec {m n : Type} [Fintype n] [DecidableEq n] (M N : Matrix m n ℂ)
    (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [mulVec_single] using this

theorem supp_mul {n : Type} [Fintype n] [DecidableEq n] (s ρ : Matrix n n ℂ) (hs : IsSupportProj s ρ) :
    s * ρ = ρ := by
  apply mat_ext_mulVec
  intro v
  have hv : ρ *ᵥ v ∈ LinearMap.range s.mulVecLin := by
    rw [hs.2.2]; exact ⟨v, rfl⟩
  obtain ⟨u, hu⟩ := hv
  rw [mulVecLin_apply] at hu
  rw [← mulVec_mulVec, ← hu, mulVec_mulVec, hs.2.1]

theorem mul_supp_zero {n : Type} [Fintype n] [DecidableEq n] (s ρ Z : Matrix n n ℂ)
    (hs : IsSupportProj s ρ) (hZ : Z * ρ = 0) : Z * s = 0 := by
  apply mat_ext_mulVec
  intro v
  have hv : s *ᵥ v ∈ LinearMap.range ρ.mulVecLin := by
    rw [← hs.2.2]; exact ⟨v, rfl⟩
  obtain ⟨u, hu⟩ := hv
  rw [mulVecLin_apply] at hu
  rw [← mulVec_mulVec, ← hu, mulVec_mulVec, hZ, zero_mulVec, zero_mulVec]

section Supp

variable {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιE] [DecidableEq ιE]

theorem aliceOp_supp (Ω : (ιA × ιB) × ιE → ℂ) (sA : Matrix ιA ιA ℂ)
    (hs : IsSupportProj sA (reducedA (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω))))) :
    (aliceOp sA : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω = Ω := by
  have h := aliceOp_zero_of Ω (1 - sA) (by rw [Matrix.sub_mul, Matrix.one_mul, supp_mul _ _ hs, sub_self])
  rw [aliceOp_sub, aliceOp_one, sub_mulVec, one_mulVec, sub_eq_zero] at h
  exact h.symm

theorem bobOp_supp (Ω : (ιA × ιB) × ιE → ℂ) (sB : Matrix ιB ιB ℂ)
    (hs : IsSupportProj sB (reducedB (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω))))) :
    (bobOp sB : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω = Ω := by
  have h := bobOp_zero_of Ω (1 - sB) (by rw [Matrix.sub_mul, Matrix.one_mul, supp_mul _ _ hs, sub_self])
  rw [bobOp_sub, bobOp_one, sub_mulVec, one_mulVec, sub_eq_zero] at h
  exact h.symm

theorem faithful_A (Ω : (ιA × ιB) × ιE → ℂ) (sA : Matrix ιA ιA ℂ)
    (hs : IsSupportProj sA (reducedA (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω)))))
    (Z : Matrix ιA ιA ℂ) (h : (aliceOp Z : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω = 0) : Z * sA = 0 :=
  mul_supp_zero _ _ _ hs (mul_reducedA_of Ω Z h)

theorem faithful_B (Ω : (ιA × ιB) × ιE → ℂ) (sB : Matrix ιB ιB ℂ)
    (hs : IsSupportProj sB (reducedB (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω)))))
    (Z : Matrix ιB ιB ℂ) (h : (bobOp Z : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω = 0) : Z * sB = 0 :=
  mul_supp_zero _ _ _ hs (mul_reducedB_of Ω Z h)

end Supp

theorem pred_iff_win' (x : Fin 4) (y : Fin 3) (a b : Fin 5) :
    G5.predicate x y a b = true ↔ win x y a b := by
  simp [G5]

theorem lost_zero (S : SelfTestG5.QPR.Strategy G5) (hS : S.winProbability = 1)
    (x : Fin 4) (y : Fin 3) (a b : Fin 5) (hl : ¬ win x y a b) :
    S.outcomeProbability x y a b = 0 := by
  have hnn : ∀ x y a b, 0 ≤ S.outcomeProbability x y a b := S.outcomeProbability_nonneg
  set L : Fin 4 → Fin 3 → ℝ := fun x y => ∑ a, ∑ b,
    if G5.predicate x y a b = true then 0 else S.outcomeProbability x y a b
  have hL : ∀ x y, 0 ≤ L x y := fun x y =>
    Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => by split_ifs; exacts [le_rfl, hnn _ _ _ _]))
  have hsplit : ∀ x y, L x y = 1 - ∑ a, ∑ b,
      if G5.predicate x y a b = true then S.outcomeProbability x y a b else 0 := by
    intro x y
    rw [← S.outcomeProbability_normalized x y, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _
    split_ifs <;> ring
  have htot : ∑ x, ∑ y, G5.questionWeight x y * L x y = 0 := by
    have h1 : ∑ x, ∑ y, G5.questionWeight x y * L x y =
        (∑ x, ∑ y, G5.questionWeight x y) - S.winProbability := by
      unfold SelfTestG5.QPR.Strategy.winProbability
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro x _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro y _
      rw [hsplit]; ring
    rw [h1, G5.weight_normalized, hS, sub_self]
  have hw : ∀ x y, G5.questionWeight x y = 1 / 12 := fun _ _ => rfl
  have hxy : L x y = 0 := by
    have hterm : ∀ x y, 0 ≤ G5.questionWeight x y * L x y := fun x y =>
      mul_nonneg (G5.weight_nonneg x y) (hL x y)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
      Finset.sum_nonneg (fun y _ => hterm x y))).mp htot x (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hterm x y)).mp h1 y (Finset.mem_univ _)
    rw [hw] at h2
    linarith [hL x y]
  have hnp : ¬ (G5.predicate x y a b = true) := fun h => hl ((pred_iff_win' x y a b).mp h)
  have hab : ∀ a b, 0 ≤ (if G5.predicate x y a b = true then 0 else S.outcomeProbability x y a b) :=
    fun a b => by split_ifs; exacts [le_rfl, hnn _ _ _ _]
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
    Finset.sum_nonneg (fun b _ => hab a b))).mp hxy a (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hab a b)).mp h1 b (Finset.mem_univ _)
  simpa [hnp] using h2

open scoped ComplexOrder in
theorem perfect_zero (S : SelfTestG5.QPR.Strategy G5) (hS : S.winProbability = 1)
    {ιE : Type} [Fintype ιE] [DecidableEq ιE] (Ω : (S.Alice × S.Bob) × ιE → ℂ)
    (hΩ : IsPurification S.state.matrix Ω)
    (x : Fin 4) (y : Fin 3) (a b : Fin 5) (hl : ¬ win x y a b) :
    (jointOp ((S.aliceMeasurement x).effect a) ((S.bobMeasurement y).effect b) :
      Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω = 0 := by
  have hP := lost_zero S hS x y a b hl
  unfold SelfTestG5.QPR.Strategy.outcomeProbability SelfTestG5.QPR.Strategy.jointEffect at hP
  rw [← hΩ, trace_partial] at hP
  have hpsd : (jointOp ((S.aliceMeasurement x).effect a) ((S.bobMeasurement y).effect b) :
      Matrix ((S.Alice × S.Bob) × ιE) _ ℂ).PosSemidef :=
    (((S.aliceMeasurement x).positive a).kronecker ((S.bobMeasurement y).positive b)).kronecker
      PosSemidef.one
  have hnn := hpsd.dotProduct_mulVec_nonneg Ω
  apply (hpsd.dotProduct_mulVec_zero_iff Ω).mp
  apply Complex.ext
  · exact hP
  · exact ((Complex.nonneg_iff.mp hnn).2).symm

theorem jointOp_mul {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype ιE] [DecidableEq ιE] (X1 X2 : Matrix ιA ιA ℂ) (Y1 Y2 : Matrix ιB ιB ℂ) :
    (jointOp (X1 * X2) (Y1 * Y2) : Matrix ((ιA × ιB) × ιE) _ ℂ) = jointOp X1 Y1 * jointOp X2 Y2 := by
  unfold jointOp
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul]

theorem conj_kron {ιA ιB ιE κA κB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype ιE] [DecidableEq ιE] [Fintype κA] [DecidableEq κA] [Fintype κB] [DecidableEq κB]
    (CA : Matrix κA ιA ℂ) (CB : Matrix κB ιB ℂ) (X : Matrix κA κA ℂ) (sB : Matrix ιB ιB ℂ)
    (hB : CBᴴ * CB = sB) :
    ((CAᴴ ⊗ₖ CBᴴ) ⊗ₖ (1 : Matrix ιE ιE ℂ)) * (aliceOp X : Matrix ((κA × κB) × ιE) _ ℂ) *
      ((CA ⊗ₖ CB) ⊗ₖ (1 : Matrix ιE ιE ℂ)) = aliceOp (CAᴴ * X * CA) * bobOp sB := by
  unfold aliceOp bobOp
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul, hB]

theorem conj_kronB {ιA ιB ιE κA κB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype ιE] [DecidableEq ιE] [Fintype κA] [DecidableEq κA] [Fintype κB] [DecidableEq κB]
    (CA : Matrix κA ιA ℂ) (CB : Matrix κB ιB ℂ) (Y : Matrix κB κB ℂ) (sA : Matrix ιA ιA ℂ)
    (hA : CAᴴ * CA = sA) :
    ((CAᴴ ⊗ₖ CBᴴ) ⊗ₖ (1 : Matrix ιE ιE ℂ)) * (bobOp Y : Matrix ((κA × κB) × ιE) _ ℂ) *
      ((CA ⊗ₖ CB) ⊗ₖ (1 : Matrix ιE ιE ℂ)) = bobOp (CBᴴ * Y * CB) * aliceOp sA := by
  unfold aliceOp bobOp
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul, hA]

end W59C2

open SelfTestG5

/-- **Lemma C.2** (arXiv:2609.24349v1, p. 27), for every identification satisfying the conclusion
of Lemma C.1. -/
theorem solution (S : SelfTestG5.QPR.Strategy G5) (hS : S.winProbability = 1)
    {ιE : Type} [Fintype ιE] [DecidableEq ιE] (Ω : (S.Alice × S.Bob) × ιE → ℂ)
    (hΩ : IsPurification S.state.matrix Ω) (sA : Matrix S.Alice S.Alice ℂ)
    (sB : Matrix S.Bob S.Bob ℂ) (hsA : IsSupportProj sA (reducedA S.state.matrix))
    (hsB : IsSupportProj sB (reducedB S.state.matrix)) :
    ∀ (kA lA kB lB : ℕ) (CA : Matrix ((Fin 4 × Fin kA) ⊕ Fin lA) S.Alice ℂ)
      (CB : Matrix ((Fin 4 × Fin kB) ⊕ Fin lB) S.Bob ℂ)
      (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ),
      IsC1Identification (fun x a => sA * (S.aliceMeasurement x).effect a * sA)
        (fun y b => sB * (S.bobMeasurement y).effect b * sB) sA sB Ω CA CB η ϕ →
      ∃ (UA : Matrix (Fin kA) (Fin lA) ℂ) (UB : Matrix (Fin kB) (Fin lB) ℂ),
        UA * UAᴴ = 1 ∧ UAᴴ * UA = 1 ∧ UB * UBᴴ = 1 ∧ UBᴴ * UB = 1 ∧
        ((UA ⊗ₖ (-UB)) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ ϕ = (1 / 2 : ℂ) • η ∧
        CA * (sA * ((S.aliceMeasurement 2).effect 3 - (S.aliceMeasurement 2).effect 2) * sA) *
            CAᴴ = (pairCoord (k := kA) (l := lA) (e4 0))ᴴ * swapBlock UA * pairCoord (k := kA) (l := lA) (e4 0) ∧
        CA * (sA * ((S.aliceMeasurement 3).effect 3 - (S.aliceMeasurement 3).effect 2) * sA) *
            CAᴴ = (pairCoord (k := kA) (l := lA) (e4 2))ᴴ * swapBlock UA * pairCoord (k := kA) (l := lA) (e4 2) ∧
        CB * (sB * ((S.bobMeasurement 1).effect 3 - (S.bobMeasurement 1).effect 2) * sB) *
            CBᴴ = (pairCoord (k := kB) (l := lB) hv)ᴴ * swapBlock UB * pairCoord (k := kB) (l := lB) hv ∧
        CB * (sB * ((S.bobMeasurement 2).effect 3 - (S.bobMeasurement 2).effect 2) * sB) *
            CBᴴ = (pairCoord (k := kB) (l := lB) kv)ᴴ * swapBlock UB * pairCoord (k := kB) (l := lB) kv := by
  intro kA lA kB lB CA CB η ϕ hC1
  obtain ⟨hCA1, hCA2, hCB1, hCB2, -, hQ, hΩ', hA⟩ := hC1
  have hρ : S.state.matrix = WildeQIT.partialTraceRight (vecMulVec Ω (star Ω)) := hΩ.symm
  rw [hρ] at hsA hsB
  have hsA2 : sA * sA = sA := hsA.2.1
  have hsB2 : sB * sB = sB := hsB.2.1
  have hsAH : sAᴴ = sA := hsA.1
  have hsBH : sBᴴ = sB := hsB.1
  have hCAs : CA * sA = CA := by rw [← hCA2, ← Matrix.mul_assoc, hCA1, Matrix.one_mul]
  have hCBs : CB * sB = CB := by rw [← hCB2, ← Matrix.mul_assoc, hCB1, Matrix.one_mul]
  have hΩA := W59C2.aliceOp_supp Ω sA hsA
  have hΩB := W59C2.bobOp_supp Ω sB hsB
  set At : Fin 4 → Fin 5 → Matrix (W59C2.XS kA lA) (W59C2.XS kA lA) ℂ :=
    fun x a => CA * (sA * (S.aliceMeasurement x).effect a * sA) * CAᴴ with hAt
  set Bt : Fin 3 → Fin 5 → Matrix (W59C2.XS kB lB) (W59C2.XS kB lB) ℂ :=
    fun y b => CB * (sB * (S.bobMeasurement y).effect b * sB) * CBᴴ with hBt
  have H : W59C2.CoordHyp At Bt η ϕ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y a b hl
      have e1 : (jointOp (sA * (S.aliceMeasurement x).effect a * sA)
          (sB * (S.bobMeasurement y).effect b * sB) : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) =
          jointOp sA sB * jointOp ((S.aliceMeasurement x).effect a) ((S.bobMeasurement y).effect b) *
            jointOp sA sB := by
        rw [W59C2.jointOp_mul, W59C2.jointOp_mul]
      have e2 : (jointOp sA sB : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω = Ω := by
        rw [← W59C2.aliceOp_bobOp, ← mulVec_mulVec, hΩB, hΩA]
      have hJ : (jointOp (sA * (S.aliceMeasurement x).effect a * sA)
          (sB * (S.bobMeasurement y).effect b * sB) : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω = 0 := by
        rw [e1, ← mulVec_mulVec, e2, ← mulVec_mulVec, W59C2.perfect_zero S hS Ω hΩ x y a b hl,
          mulVec_zero]
      rw [← hΩ', hAt, hBt]
      simp only []
      rw [W59C2.restrict_zero CA CB _ _ (by rw [hCA2, Matrix.mul_assoc, hsA2])
        (by rw [hCB2, Matrix.mul_assoc, hsB2]), hJ, mulVec_zero]
    · intro X hX
      rw [← hΩ'] at hX
      have h1 := congrArg (fun v => ((CAᴴ ⊗ₖ CBᴴ) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ v) hX
      simp only [mulVec_zero] at h1
      rw [mulVec_mulVec, mulVec_mulVec, W59C2.conj_kron CA CB X sB hCB2, ← mulVec_mulVec, hΩB] at h1
      have h2 := W59C2.faithful_A Ω sA hsA _ h1
      rw [Matrix.mul_assoc, hCAs] at h2
      calc X = (CA * CAᴴ) * X * (CA * CAᴴ) := by rw [hCA1, Matrix.one_mul, Matrix.mul_one]
        _ = CA * (CAᴴ * X * CA) * CAᴴ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h2, Matrix.mul_zero, Matrix.zero_mul]
    · intro Y hY
      rw [← hΩ'] at hY
      have h1 := congrArg (fun v => ((CAᴴ ⊗ₖ CBᴴ) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ v) hY
      simp only [mulVec_zero] at h1
      rw [mulVec_mulVec, mulVec_mulVec, W59C2.conj_kronB CA CB Y sA hCA2, ← mulVec_mulVec, hΩA] at h1
      have h2 := W59C2.faithful_B Ω sB hsB _ h1
      rw [Matrix.mul_assoc, hCBs] at h2
      calc Y = (CB * CBᴴ) * Y * (CB * CBᴴ) := by rw [hCB1, Matrix.one_mul, Matrix.mul_one]
        _ = CB * (CBᴴ * Y * CB) * CBᴴ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h2, Matrix.mul_zero, Matrix.zero_mul]
    · intro x
      simp only [hAt]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
        (S.aliceMeasurement x).complete, Matrix.mul_one, hsA2, hCAs, hCA1]
    · intro y
      simp only [hBt]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
        (S.bobMeasurement y).complete, Matrix.mul_one, hsB2, hCBs, hCB1]
    · intro x a
      simp only [hAt]
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
        conjTranspose_conjTranspose, hsAH, ((S.aliceMeasurement x).positive a).1]
      simp only [Matrix.mul_assoc]
    · intro y b
      simp only [hBt]
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
        conjTranspose_conjTranspose, hsBH, ((S.bobMeasurement y).positive b).1]
      simp only [Matrix.mul_assoc]
    · intro x a h; exact hA x a h
    · intro i; exact hQ i
  obtain ⟨UA, UB, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := W59C2.coord_main H
  refine ⟨UA, UB, h1, h2, h3, h4, h5, ?_, ?_, ?_, ?_⟩
  · rw [← h6]; simp only [hAt, Matrix.mul_sub, Matrix.sub_mul]
  · rw [← h7]; simp only [hAt, Matrix.mul_sub, Matrix.sub_mul]
  · rw [← h8]; simp only [hBt, Matrix.mul_sub, Matrix.sub_mul]
  · rw [← h9]; simp only [hBt, Matrix.mul_sub, Matrix.sub_mul]
