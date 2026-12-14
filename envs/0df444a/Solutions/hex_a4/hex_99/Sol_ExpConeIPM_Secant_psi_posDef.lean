-- Prove2me | solution 1 for ExpConeIPM.Secant.psi_posDef
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:14:10.874898+00:00
-- url     : https://prove2.me/submissions/062548bc-0c0b-45da-af37-9512c5390d6e

import Mathlib
import Definitions.hex_b0.hex_22.Def_ExpConeIPM_Secant_Recursion

open Matrix ExpConeIPM.Secant

private noncomputable def liftCols {ι κ : Type} [DecidableEq ι]
    (a : ι) (f : κ → ι) (c : κ → ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j => (Pi.single (f j) 1 - c j • Pi.single a 1 : ι → ℝ) i

private lemma liftCols_injective {ι κ : Type} [DecidableEq ι] [Fintype κ]
    (a : ι) (f : κ → ι) (c : κ → ℝ) (hf : Function.Injective f) (ha : ∀ j, f j ≠ a) :
    Function.Injective (liftCols a f c).mulVec := by
  classical
  have row_eq (i : κ) : (liftCols a f c).row (f i) = Pi.single i 1 := by
    funext j
    simp [liftCols, Matrix.row, Pi.single_apply, hf.eq_iff, (ha i).symm, eq_comm]
  intro x y h
  funext i
  simpa only [mulVec_apply, row_eq, single_one_dotProduct] using congrFun h (f i)

private lemma mul_liftCols_apply {ι κ : Type} [DecidableEq ι] [Fintype ι] {n : ℕ}
    (A : Matrix (Fin n) ι ℝ) (a : ι) (f : κ → ι) (c : κ → ℝ) (i : Fin n) (j : κ) :
    (A * liftCols a f c) i j = A i (f j) - c j * A i a := by
  change (A *ᵥ (Pi.single (f j) 1 - c j • Pi.single a 1)) i = _
  rw [mulVec_sub, mulVec_smul, mulVec_single_one, mulVec_single_one]
  rfl

private lemma correction_apply {n p : ℕ} (Y S : Matrix (Fin n) (Fin p) ℝ)
    (a : Fin p) (r : ℝ) (i : Fin n) (j : Fin p) :
    (Y - vecMulVec (r • (Y *ᵥ unitVec a)) (r • (Y *ᵥ unitVec a)) * S) i j =
      Y i j - (r * r * (Yᵀ * S) a j) * Y i a := by
  rw [unitVec, mulVec_single_one, Matrix.sub_apply, vecMulVec_mul, vecMulVec_apply, smul_vecMul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  change Y i j - r * Y i a * (r * (Yᵀ * S) a j) = _
  ring

-- Both updated column families are multiplied by the same full-column-rank matrix.
private lemma step_posDef {n p : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Y S : Matrix (Fin n) (Fin p) ℝ) (g : ι → Fin p) (a : ι) (f : κ → ι)
    (hf : Function.Injective f) (ha : ∀ j, f j ≠ a)
    (h : ((Yᵀ * S).submatrix g g).PosDef) :
    (((step (g a) Y S).1ᵀ * (step (g a) Y S).2).submatrix (g ∘ f) (g ∘ f)).PosDef := by
  let r := (Real.sqrt (colInner Y S (g a)))⁻¹
  let c := fun j => r * r * (Yᵀ * S) (g a) (g (f j))
  let T := liftCols a f c
  let A := Y.submatrix id g
  let B := S.submatrix id g
  have symm (j : κ) : (Sᵀ * Y) (g a) (g (f j)) = (Yᵀ * S) (g a) (g (f j)) := by
    have he : Sᵀ * Y = (Yᵀ * S)ᵀ := by rw [transpose_mul, transpose_transpose]
    rw [he, transpose_apply]
    simpa only [star_trivial, submatrix_apply] using h.isHermitian.apply a (f j)
  have hY : (step (g a) Y S).1.submatrix id (g ∘ f) = A * T := by
    ext i j
    exact (correction_apply Y S (g a) r i (g (f j))).trans
      (mul_liftCols_apply A a f c i j).symm
  have hS : (step (g a) Y S).2.submatrix id (g ∘ f) = B * T := by
    ext i j
    have he := correction_apply S Y (g a) r i (g (f j))
    rw [symm j] at he
    exact he.trans (mul_liftCols_apply B a f c i j).symm
  change (((step (g a) Y S).1.submatrix id (g ∘ f))ᵀ *
    (step (g a) Y S).2.submatrix id (g ∘ f)).PosDef
  rw [hY, hS, transpose_mul]
  change (Aᵀ * B).PosDef at h
  have ht : Function.Injective T.mulVec := liftCols_injective a f c hf ha
  simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
    h.conjTranspose_mul_mul_same ht

theorem solution {n p : ℕ} (Y₀ S₀ : Matrix (Fin n) (Fin p) ℝ) (hPD : (Y₀ᵀ * S₀).PosDef)
    (k : ℕ) (hk : k < p) :
    (Ψ Y₀ S₀ k).PosDef ∧ 0 < d Y₀ S₀ ⟨k, hk⟩ := by
  have hψ : (Ψ Y₀ S₀ k).PosDef := by
    induction k with
    | zero =>
      exact hPD.submatrix (e := fun j : {j : Fin p // 0 ≤ j.val} => j.val)
        Subtype.val_injective
    | succ k ih =>
      have hk' : k < p := Nat.lt_of_succ_lt hk
      let a : {j : Fin p // k ≤ j.val} := ⟨⟨k, hk'⟩, le_rfl⟩
      let f : {j : Fin p // k + 1 ≤ j.val} → {j : Fin p // k ≤ j.val} :=
        fun j => ⟨j.val, Nat.le_of_succ_le j.property⟩
      have hf : Function.Injective f := by
        intro i j h
        have he := congrArg Subtype.val h
        exact Subtype.ext he
      have ha : ∀ j, f j ≠ a := by
        intro j h
        have he : j.val.val = k := congrArg (fun i => i.val.val) h
        exact (Nat.ne_of_gt j.property) he
      unfold Ψ Ys Ss
      rw [pair, dif_pos hk']
      exact step_posDef (Ys Y₀ S₀ k) (Ss Y₀ S₀ k) Subtype.val a f hf ha (ih hk')
  refine ⟨hψ, ?_⟩
  unfold d colInner unitVec
  rw [mulVec_single_one, mulVec_single_one]
  exact hψ.diag_pos (i := ⟨⟨k, hk⟩, le_rfl⟩)
