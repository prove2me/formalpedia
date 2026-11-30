-- Prove2me | solution 1 for ExplicitTensorBarrier694.Explicit.Found.borderRank_transform_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:05:47.480155+00:00
-- url     : https://prove2.me/submissions/cd97067e-a64c-4c3e-82c4-01aaa023ed53

import Mathlib
import Definitions.hex_d3.hex_a6.Def_ExplicitTensorBarrier694_Explicit_Tensors
import Theorems.hex_ce.hex_67.Thm_ExplicitTensorBarrier694_Explicit_Found_ordinaryRank_le_iff
import Theorems.hex_a8.hex_dc.Thm_ExplicitTensorBarrier694_Explicit_Found_borderRank_le_iff

open ExplicitTensorBarrier694.Explicit

namespace FDTr

variable {a b c a' b' c' : ℕ}

/-- The multilinear transform `(P ⊗ Q ⊗ R) T`. -/
def tr (P : Matrix (Fin a') (Fin a) ℂ) (Q : Matrix (Fin b') (Fin b) ℂ)
    (R : Matrix (Fin c') (Fin c) ℂ) (T : Tensor a b c) : Tensor a' b' c' :=
  fun i j k => ∑ i₀, ∑ j₀, ∑ k₀, P i i₀ * Q j j₀ * R k k₀ * T i₀ j₀ k₀

lemma tr_add (P : Matrix (Fin a') (Fin a) ℂ) (Q : Matrix (Fin b') (Fin b) ℂ)
    (R : Matrix (Fin c') (Fin c) ℂ) (S T : Tensor a b c) :
    tr P Q R (S + T) = tr P Q R S + tr P Q R T := by
  funext i j k
  simp [tr, mul_add, Finset.sum_add_distrib]

lemma tr_zero (P : Matrix (Fin a') (Fin a) ℂ) (Q : Matrix (Fin b') (Fin b) ℂ)
    (R : Matrix (Fin c') (Fin c) ℂ) : tr P Q R (0 : Tensor a b c) = 0 := by
  funext i j k
  simp [tr]

/-- `tr` as an additive homomorphism. -/
def trHom (P : Matrix (Fin a') (Fin a) ℂ) (Q : Matrix (Fin b') (Fin b) ℂ)
    (R : Matrix (Fin c') (Fin c) ℂ) : Tensor a b c →+ Tensor a' b' c' :=
  AddMonoidHom.mk' (tr P Q R) (tr_add P Q R)

lemma tr_pure (P : Matrix (Fin a') (Fin a) ℂ) (Q : Matrix (Fin b') (Fin b) ℂ)
    (R : Matrix (Fin c') (Fin c) ℂ) (x : Fin a → ℂ) (y : Fin b → ℂ) (z : Fin c → ℂ) :
    tr P Q R (pure x y z) = pure (P.mulVec x) (Q.mulVec y) (R.mulVec z) := by
  funext i j k
  simp only [tr, ExplicitTensorBarrier694.Explicit.pure, Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i₀ _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j₀ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k₀ _
  ring

lemma ordinaryRank_tr_le (P : Matrix (Fin a') (Fin a) ℂ) (Q : Matrix (Fin b') (Fin b) ℂ)
    (R : Matrix (Fin c') (Fin c) ℂ) (T : Tensor a b c) :
    ordinaryRank (tr P Q R T) ≤ ordinaryRank T := by
  have key : ∀ r, ordinaryRank T ≤ r → ordinaryRank (tr P Q R T) ≤ r := by
    intro r hr
    obtain ⟨x, y, z, hT⟩ := (ExplicitTensorBarrier694.Explicit.Found.ordinaryRank_le_iff T r).1 hr
    refine (ExplicitTensorBarrier694.Explicit.Found.ordinaryRank_le_iff _ _).2
      ⟨fun l => P.mulVec (x l), fun l => Q.mulVec (y l), fun l => R.mulVec (z l), ?_⟩
    have h1 : tr P Q R T = trHom P Q R T := rfl
    rw [h1, hT, map_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    exact tr_pure P Q R (x l) (y l) (z l)
  exact key _ le_rfl

lemma continuous_tr (P : Matrix (Fin a') (Fin a) ℂ) (Q : Matrix (Fin b') (Fin b) ℂ)
    (R : Matrix (Fin c') (Fin c) ℂ) : Continuous (tr P Q R) := by
  unfold tr
  fun_prop

end FDTr

theorem solution {a b c a' b' c' : ℕ} (T : Tensor a b c)
    (P : Matrix (Fin a') (Fin a) ℂ) (Q : Matrix (Fin b') (Fin b) ℂ)
    (R : Matrix (Fin c') (Fin c) ℂ) :
    borderRank (fun i j k => ∑ i₀, ∑ j₀, ∑ k₀, P i i₀ * Q j j₀ * R k k₀ * T i₀ j₀ k₀ :
      Tensor a' b' c') ≤ borderRank T := by
  change borderRank (FDTr.tr P Q R T) ≤ borderRank T
  have hT := (ExplicitTensorBarrier694.Explicit.Found.borderRank_le_iff T (borderRank T)).1 le_rfl
  refine (ExplicitTensorBarrier694.Explicit.Found.borderRank_le_iff _ _).2 ?_
  have h1 := image_closure_subset_closure_image (FDTr.continuous_tr P Q R)
    (s := {S : Tensor a b c | ordinaryRank S ≤ borderRank T})
  have h2 : FDTr.tr P Q R '' {S : Tensor a b c | ordinaryRank S ≤ borderRank T} ⊆
      {S' : Tensor a' b' c' | ordinaryRank S' ≤ borderRank T} := by
    rintro _ ⟨S, hS, rfl⟩
    exact (FDTr.ordinaryRank_tr_le P Q R S).trans hS
  exact closure_mono h2 (h1 ⟨T, hT, rfl⟩)
