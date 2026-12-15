-- Prove2me | solution 1 for BoundEntPPT.localOutput_ppt
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:54:45.003598+00:00
-- url     : https://prove2.me/submissions/fd183e7b-50f7-432b-b237-3df4899fd195

import Mathlib
import Definitions.hex_f7.hex_17.Def_QAlgorithms_Papers_Independent_Information100_P04
import Definitions.hex_fb.hex_42.Def_BoundEntPPT_localOutput
open scoped Matrix ComplexOrder


namespace BoundEntPPT
open QAlgorithms.Papers.Independent.Information100.P04

lemma gamma_copies {A B : Type*} (X : Matrix (A × B) (A × B) ℂ) (n : ℕ) :
    gamma (copies X n) = copies (gamma X) n := rfl

lemma copies_psd {A B : Type*} [Fintype A] [Fintype B] (X : Matrix (A × B) (A × B) ℂ)
    (hX : X.PosSemidef) (n : ℕ) : (copies X n).PosSemidef := by
  induction n with
  | zero =>
    have : copies X 0 = 1 := by
      ext i j; simp [copies, Matrix.one_apply, Subsingleton.elim i j]
    rw [this]; exact Matrix.PosSemidef.one
  | succ n ih =>
    let e : ((Fin (n+1) → A) × (Fin (n+1) → B)) → (A × B) × ((Fin n → A) × (Fin n → B)) :=
      fun i => ((i.1 0, i.2 0), (Fin.tail i.1, Fin.tail i.2))
    have h := (hX.kronecker ih).submatrix e
    have heq : copies X (n+1) =
        (Matrix.kroneckerMap (fun x y : ℂ => x * y) X (copies X n)).submatrix e e := by
      ext i j
      simp [copies, Fin.prod_univ_succ, e, Matrix.kroneckerMap_apply, Fin.tail]
    rw [heq]; exact h

lemma gamma_sum {A B ι : Type*} [Fintype ι] (f : ι → Matrix (A × B) (A × B) ℂ) :
    gamma (∑ i, f i) = ∑ i, gamma (f i) := by
  ext i j; simp [gamma, Matrix.sum_apply]

lemma gamma_conj {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (A : Matrix K I ℂ) (B : Matrix L J ℂ) (X : Matrix (I × J) (I × J) ℂ) :
    gamma (Matrix.kronecker A B * X * (Matrix.kronecker A B)ᴴ) =
      Matrix.kronecker A (B.map (starRingEnd ℂ)) * gamma X *
        (Matrix.kronecker A (B.map (starRingEnd ℂ)))ᴴ := by
  ext ⟨k, l⟩ ⟨k', l'⟩
  simp only [gamma, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Matrix.map_apply, Complex.star_def, map_mul, Complex.conj_conj, Finset.sum_mul, Finset.mul_sum, Matrix.kronecker]
  refine Finset.sum_congr rfl fun a' _ => ?_
  conv_lhs => rw [Finset.sum_comm]; enter [2, a]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun b' _ => ?_
  ring

theorem localOutput_ppt' {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J] (ρ : Matrix (I × J) (I × J) ℂ)
    (hT : (gamma ρ).PosSemidef)
    (N : ℕ) {m : ℕ} (A : Fin m → Matrix K (Fin N → I) ℂ) (B : Fin m → Matrix L (Fin N → J) ℂ) :
    (gamma (localOutput ρ N A B)).PosSemidef := by
  unfold localOutput
  rw [gamma_sum]
  refine Matrix.posSemidef_sum _ fun i _ => ?_
  rw [gamma_conj, gamma_copies]
  exact (copies_psd _ hT N).mul_mul_conjTranspose_same _

end BoundEntPPT

open BoundEntPPT in
theorem solution {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J] (ρ : Matrix (I × J) (I × J) ℂ)
    (hT : (QAlgorithms.Papers.Independent.Information100.P04.gamma ρ).PosSemidef)
    (N : ℕ) {m : ℕ} (A : Fin m → Matrix K (Fin N → I) ℂ) (B : Fin m → Matrix L (Fin N → J) ℂ) :
    (QAlgorithms.Papers.Independent.Information100.P04.gamma
      (BoundEntPPT.localOutput ρ N A B)).PosSemidef :=
  BoundEntPPT.localOutput_ppt' ρ hT N A B
