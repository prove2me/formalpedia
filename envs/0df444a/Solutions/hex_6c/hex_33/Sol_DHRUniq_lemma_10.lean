-- Prove2me | solution 1 for DHRUniq.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T17:45:34.18413+00:00
-- url     : https://prove2.me/submissions/df58ee0c-be90-459c-b844-ad9c36707dd9

import Mathlib
import Definitions.hex_0b.hex_a9.Def_DHRUniq_BipartiteFunctional
import Definitions.hex_8d.hex_29.Def_DHRUniq_LocallyInvariant
import Definitions.hex_86.hex_18.Def_DHRUniq_E4
import Definitions.hex_6c.hex_40.Def_DHRUniq_E4prime
import Definitions.hex_bd.hex_74.Def_DHRUniq_P4
import Definitions.hex_6a.hex_45.Def_DHRUniq_P4prime

open Matrix Kronecker
open scoped ComplexOrder MatrixOrder
open DHRUniq
open ObliviousRSP (pureState)
open WildeQIT (IsDensityOperator)
open WildeQIT.EntManip (tensorPowVec)

private def finMulArrowEquiv (α : Type) (m n : ℕ) : (Fin (m * n) → α) ≃ (Fin n → Fin m → α) where
  toFun f i j := f (finProdFinEquiv (j, i))
  invFun g k := g (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1
  left_inv f := by
    ext k
    exact congrArg f (finProdFinEquiv.apply_symm_apply k)
  right_inv g := by ext i j; simp

private lemma posSemidef_kronecker {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A ⊗ₖ B).PosSemidef := by
  have hA0 : (0 : Matrix α α ℂ) ≤ A := Matrix.nonneg_iff_posSemidef.mpr hA
  have hB0 : (0 : Matrix β β ℂ) ≤ B := Matrix.nonneg_iff_posSemidef.mpr hB
  have h1 : A = (CFC.sqrt A)ᴴ * CFC.sqrt A := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self A hA0]
  have h2 : B = (CFC.sqrt B)ᴴ * CFC.sqrt B := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self B hB0]
  have hkr_conj : (CFC.sqrt A ⊗ₖ CFC.sqrt B)ᴴ = (CFC.sqrt A)ᴴ ⊗ₖ (CFC.sqrt B)ᴴ := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  have hkr : A ⊗ₖ B = (CFC.sqrt A ⊗ₖ CFC.sqrt B)ᴴ * (CFC.sqrt A ⊗ₖ CFC.sqrt B) := by
    rw [hkr_conj, ← Matrix.mul_kronecker_mul, ← h1, ← h2]
  rw [hkr]
  exact Matrix.posSemidef_conjTranspose_mul_self (CFC.sqrt A ⊗ₖ CFC.sqrt B)

private lemma tensorPowMat_posSemidef {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : Matrix (a × b) (a × b) ℂ) (hρ : ρ.PosSemidef) :
    ∀ n : ℕ, (tensorPowMat ρ n).PosSemidef
  | 0 => by
    have h1 : tensorPowMat ρ 0 = (1 : Matrix ((Fin 0 → a) × (Fin 0 → b)) _ ℂ) := by
      ext z w
      have hzw : z = w := Subsingleton.elim z w
      subst hzw
      simp [tensorPowMat]
    rw [h1]
    exact Matrix.PosSemidef.one
  | n + 1 => by
    let e : (Fin (n + 1) → a) × (Fin (n + 1) → b) → (a × b) × ((Fin n → a) × (Fin n → b)) :=
      fun z => ((z.1 0, z.2 0), (Fin.tail z.1, Fin.tail z.2))
    have hsub : tensorPowMat ρ (n + 1) = (ρ ⊗ₖ tensorPowMat ρ n).submatrix e e := by
      ext z w
      simp [tensorPowMat, e, Matrix.kroneckerMap_apply, Fin.prod_univ_succ, Fin.tail]
    rw [hsub]
    exact (posSemidef_kronecker hρ (tensorPowMat_posSemidef ρ hρ n)).submatrix e

private def prodArrowEquiv (a b : Type) (n : ℕ) :
    ((Fin n → a) × (Fin n → b)) ≃ (Fin n → a × b) where
  toFun z i := (z.1 i, z.2 i)
  invFun f := (fun i => (f i).1, fun i => (f i).2)
  left_inv z := by cases z; rfl
  right_inv f := by ext i <;> rfl

private lemma tensorPowMat_trace {a b : Type} [Fintype a] [Fintype b]
    (ρ : Matrix (a × b) (a × b) ℂ) (n : ℕ) :
    (tensorPowMat ρ n).trace = ρ.trace ^ n := by
  simp only [Matrix.trace, Matrix.diag_apply, tensorPowMat, Matrix.of_apply]
  have h1 : ∑ z : (Fin n → a) × (Fin n → b), ∏ i, ρ (z.1 i, z.2 i) (z.1 i, z.2 i) =
      ∑ f : Fin n → a × b, ∏ i, ρ (f i) (f i) :=
    Fintype.sum_equiv (prodArrowEquiv a b n) _ _ (fun _ => rfl)
  rw [h1, ← Fintype.prod_sum (fun (_ : Fin n) (p : a × b) => ρ p p)]
  simp

private lemma isDensityOperator_tensorPowMat {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : Matrix (a × b) (a × b) ℂ) (n : ℕ)
    (hρ : IsDensityOperator ρ) : IsDensityOperator (tensorPowMat ρ n) :=
  ⟨tensorPowMat_posSemidef ρ hρ.1 n, by rw [tensorPowMat_trace, hρ.2, one_pow]⟩

private lemma tensorPowMat_mul_eq_submatrix {a b : Type} (ρ : Matrix (a × b) (a × b) ℂ) (m n : ℕ) :
    (tensorPowMat ρ (m * n)).submatrix
      (Prod.map (finMulArrowEquiv a m n).symm (finMulArrowEquiv b m n).symm)
      (Prod.map (finMulArrowEquiv a m n).symm (finMulArrowEquiv b m n).symm) =
    tensorPowMat (tensorPowMat ρ m) n := by
  ext z w
  simp only [Matrix.submatrix_apply, Prod.map, tensorPowMat, Matrix.of_apply,
    finMulArrowEquiv, Equiv.coe_fn_symm_mk]
  rw [← Equiv.prod_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.prod_prod_type_right]

private lemma isDensityOperator_pureState {ι : Type} [Fintype ι] [DecidableEq ι]
    (ψ : ι → ℂ) (hψ : IsUnitVec ψ) : IsDensityOperator (pureState ψ) := by
  constructor
  · let R : Matrix (Fin 1) ι ℂ := Matrix.of fun _ j => star (ψ j)
    have h : pureState ψ = Rᴴ * R := by
      ext i j
      simp [R, pureState, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [h]
    exact Matrix.posSemidef_conjTranspose_mul_self R
  · simp only [Matrix.trace, Matrix.diag_apply, pureState, Matrix.vecMulVec_apply, Pi.star_apply,
      Complex.star_def]
    have hsum : ∀ z : ι, ψ z * starRingEnd ℂ (ψ z) = ((‖ψ z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hsum, ← Complex.ofReal_sum]
    rw [hψ, Complex.ofReal_one]

private lemma isUnitVec_tensorPowVec {a b : Type} [Fintype a] [Fintype b]
    (ψ : a × b → ℂ) (hψ : IsUnitVec ψ) (n : ℕ) : IsUnitVec (tensorPowVec ψ n) := by
  unfold IsUnitVec tensorPowVec
  have h1 : ∀ z : (Fin n → a) × (Fin n → b),
      ‖∏ i : Fin n, ψ (z.1 i, z.2 i)‖ ^ 2 = ∏ i : Fin n, ‖ψ (z.1 i, z.2 i)‖ ^ 2 := fun z => by
    rw [norm_prod, Finset.prod_pow]
  simp_rw [h1]
  have h2 : ∑ z : (Fin n → a) × (Fin n → b), ∏ i, ‖ψ (z.1 i, z.2 i)‖ ^ 2 =
      ∑ f : Fin n → a × b, ∏ i, ‖ψ (f i)‖ ^ 2 :=
    Fintype.sum_equiv (prodArrowEquiv a b n) _ _ (fun _ => rfl)
  rw [h2, ← Fintype.prod_sum (fun (_ : Fin n) (p : a × b) => ‖ψ p‖ ^ 2)]
  simp [show ∑ x : a × b, ‖ψ x‖ ^ 2 = 1 from hψ]

private lemma pureState_tensorPowVec_mul_eq_submatrix {a b : Type} (ψ : a × b → ℂ) (m n : ℕ) :
    (pureState (tensorPowVec ψ (m * n))).submatrix
      (Prod.map (finMulArrowEquiv a m n).symm (finMulArrowEquiv b m n).symm)
      (Prod.map (finMulArrowEquiv a m n).symm (finMulArrowEquiv b m n).symm) =
    pureState (tensorPowVec (tensorPowVec ψ m) n) := by
  ext z w
  simp only [Matrix.submatrix_apply, Prod.map, pureState, Matrix.vecMulVec_apply,
    Pi.star_apply, tensorPowVec, finMulArrowEquiv, Equiv.coe_fn_symm_mk]
  congr 1
  · rw [← Equiv.prod_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.prod_prod_type_right]
  · congr 1
    rw [← Equiv.prod_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.prod_prod_type_right]

private lemma eq_of_abs_sub_le_pos {x y : ℝ} (h : ∀ ε : ℝ, 0 < ε → |x - y| ≤ ε) : x = y := by
  by_contra hne
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have := h (|x - y| / 2) (half_pos hpos)
  linarith

theorem solution (E : BipartiteFunctional) (hE : LocallyInvariant E) :
    (E4prime E ↔ E4 E) ∧ (P4prime E ↔ P4 E) := by
  constructor
  · constructor
    · intro hE4' a b _ _ _ _ ρ m hm hρ
      apply eq_of_abs_sub_le_pos
      intro ε hε
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
      have hρm : IsDensityOperator (tensorPowMat ρ m) := isDensityOperator_tensorPowMat ρ m hρ
      obtain ⟨N₁, hN₁_pos, hN₁⟩ := hE4' ρ (ε / 2) (half_pos hε) hρ
      obtain ⟨N₂, hN₂_pos, hN₂⟩ := hE4' (tensorPowMat ρ m) (ε / 2) (half_pos hε) hρm
      let n := max N₁ N₂
      have hn₂ : N₂ ≤ n := le_max_right N₁ N₂
      have hmn₁ : N₁ ≤ m * n := le_trans (le_max_left N₁ N₂) (Nat.le_mul_of_pos_left n hm)
      have h1 := hN₁ (m * n) hmn₁
      have h2 := hN₂ n hn₂
      have hrel : E (tensorPowMat (tensorPowMat ρ m) n) = E (tensorPowMat ρ (m * n)) := by
        rw [← tensorPowMat_mul_eq_submatrix ρ m n]
        exact hE (finMulArrowEquiv a m n) (finMulArrowEquiv b m n) (tensorPowMat ρ (m * n))
          (isDensityOperator_tensorPowMat ρ (m * n) hρ)
      rw [hrel] at h2
      have hdiv : E (tensorPowMat ρ (m * n)) / ((m * n : ℕ) : ℝ) =
          (E (tensorPowMat ρ (m * n)) / (n : ℝ)) / (m : ℝ) := by
        rw [Nat.cast_mul, div_div, mul_comm (n : ℝ) (m : ℝ)]
      rw [hdiv] at h1
      have h2m_lo : (E (tensorPowMat ρ (m * n)) / (n : ℝ)) / (m : ℝ) - ε / 2 / (m : ℝ) ≤
          E (tensorPowMat ρ m) / (m : ℝ) := by
        have := div_le_div_of_nonneg_right h2.1 hm_pos.le
        rwa [sub_div] at this
      have h2m_hi : E (tensorPowMat ρ m) / (m : ℝ) ≤
          (E (tensorPowMat ρ (m * n)) / (n : ℝ)) / (m : ℝ) + ε / 2 / (m : ℝ) := by
        have := div_le_div_of_nonneg_right h2.2 hm_pos.le
        rwa [add_div] at this
      have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hεm : ε / 2 / (m : ℝ) ≤ ε / 2 := div_le_self (half_pos hε).le hm_ge1
      rw [abs_le]
      constructor <;> linarith
    · intro hE4 a b _ _ _ _ ρ ε hε hρ
      refine ⟨1, Nat.one_pos, fun n hn => ?_⟩
      rw [hE4 ρ n hn hρ]
      constructor <;> linarith
  · constructor
    · intro hP4' a b _ _ _ _ ψ m hm hψ
      apply eq_of_abs_sub_le_pos
      intro ε hε
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
      have hψm : IsUnitVec (tensorPowVec ψ m) := isUnitVec_tensorPowVec ψ hψ m
      obtain ⟨N₁, _, hN₁⟩ := hP4' ψ (ε / 2) (half_pos hε) hψ
      obtain ⟨N₂, _, hN₂⟩ := hP4' (tensorPowVec ψ m) (ε / 2) (half_pos hε) hψm
      let n := max N₁ N₂
      have hn₂ : N₂ ≤ n := le_max_right N₁ N₂
      have hmn₁ : N₁ ≤ m * n := le_trans (le_max_left N₁ N₂) (Nat.le_mul_of_pos_left n hm)
      have h1 := hN₁ (m * n) hmn₁
      have h2 := hN₂ n hn₂
      have hrel : E (pureState (tensorPowVec (tensorPowVec ψ m) n)) =
          E (pureState (tensorPowVec ψ (m * n))) := by
        rw [← pureState_tensorPowVec_mul_eq_submatrix ψ m n]
        exact hE (finMulArrowEquiv a m n) (finMulArrowEquiv b m n)
          (pureState (tensorPowVec ψ (m * n)))
          (isDensityOperator_pureState _ (isUnitVec_tensorPowVec ψ hψ (m * n)))
      rw [hrel] at h2
      have hdiv : E (pureState (tensorPowVec ψ (m * n))) / ((m * n : ℕ) : ℝ) =
          (E (pureState (tensorPowVec ψ (m * n))) / (n : ℝ)) / (m : ℝ) := by
        rw [Nat.cast_mul, div_div, mul_comm (n : ℝ) (m : ℝ)]
      rw [hdiv] at h1
      have h2m_lo : (E (pureState (tensorPowVec ψ (m * n))) / (n : ℝ)) / (m : ℝ) - ε / 2 / (m : ℝ) ≤
          E (pureState (tensorPowVec ψ m)) / (m : ℝ) := by
        have := div_le_div_of_nonneg_right h2.1 hm_pos.le
        rwa [sub_div] at this
      have h2m_hi : E (pureState (tensorPowVec ψ m)) / (m : ℝ) ≤
          (E (pureState (tensorPowVec ψ (m * n))) / (n : ℝ)) / (m : ℝ) + ε / 2 / (m : ℝ) := by
        have := div_le_div_of_nonneg_right h2.2 hm_pos.le
        rwa [add_div] at this
      have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hεm : ε / 2 / (m : ℝ) ≤ ε / 2 := div_le_self (half_pos hε).le hm_ge1
      rw [abs_le]
      constructor <;> linarith
    · intro hP4 a b _ _ _ _ ψ ε hε hψ
      refine ⟨1, Nat.one_pos, fun n hn => ?_⟩
      rw [hP4 ψ n hn hψ]
      constructor <;> linarith
