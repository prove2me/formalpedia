-- Prove2me | solution 1 for ExtremalForrelation.Nonadaptive.orth_basics
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:50:12.068817+00:00
-- url     : https://prove2.me/submissions/f8d36268-638c-47d8-8a0a-925a4921ace4

import Mathlib
import Definitions.hex_8e.hex_be.Def_ExtremalForrelation_Nonadaptive_Basic

open Classical
namespace ExtremalForrelation.Nonadaptive.OrthBasicsAux
open ExtremalForrelation.Nonadaptive

/-- the dot product bilinear form -/
noncomputable def dotB (n : ℕ) : LinearMap.BilinForm (ZMod 2) (V n) := (1 : Matrix (Fin n) (Fin n) (ZMod 2)).toBilin'

lemma dotB_apply {n : ℕ} (x y : V n) : dotB n x y = dot x y := by
  simp [dotB, Matrix.toBilin'_apply', dot, dotProduct]

lemma orth_eq {n : ℕ} (W : Submodule (ZMod 2) (V n)) : orth W = (dotB n).orthogonal W := by
  ext y
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, dotB_apply]
  rfl

lemma dotB_nondeg (n : ℕ) : (dotB n).Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ (by simp)

lemma dotB_refl (n : ℕ) : (dotB n).IsRefl := by
  intro x y h
  rw [dotB_apply] at h ⊢
  rw [← h]; unfold dot; exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

theorem orth_basics' {n : ℕ} (W : Submodule (ZMod 2) (V n)) :
    Module.finrank (ZMod 2) (orth W) = n - Module.finrank (ZMod 2) W ∧ orth (orth W) = W := by
  constructor
  · rw [orth_eq, LinearMap.BilinForm.finrank_orthogonal (dotB_nondeg n)]
    simp
  · rw [orth_eq, orth_eq]
    exact LinearMap.BilinForm.orthogonal_orthogonal (dotB_nondeg n) (dotB_refl n) W

theorem card_basics {n : ℕ} (W : Submodule (ZMod 2) (V n)) :
    Nat.card W = 2 ^ Module.finrank (ZMod 2) W ∧
    Nat.card (V n ⧸ W) = 2 ^ (n - Module.finrank (ZMod 2) W) := by
  have hW : Nat.card W = 2 ^ Module.finrank (ZMod 2) W := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2)]; simp
  have hV : Nat.card (V n) = 2 ^ n := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2)]; simp
  refine ⟨hW, ?_⟩
  have h := Submodule.card_eq_card_quotient_mul_card W
  rw [hV, hW] at h
  have hle : Module.finrank (ZMod 2) W ≤ n := by
    have := Submodule.finrank_le W; simpa using this
  have : (2:ℕ) ^ n = 2 ^ (n - Module.finrank (ZMod 2) W) * 2 ^ Module.finrank (ZMod 2) W := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [this, mul_comm] at h
  exact (Nat.eq_of_mul_eq_mul_left (by positivity) h).symm
end ExtremalForrelation.Nonadaptive.OrthBasicsAux

open ExtremalForrelation.Nonadaptive in
theorem solution {n : ℕ} (W : Submodule (ZMod 2) (V n)) :
    Module.finrank (ZMod 2) (orth W) = n - Module.finrank (ZMod 2) W ∧ orth (orth W) = W ∧
    Nat.card W = 2 ^ Module.finrank (ZMod 2) W ∧
    Nat.card (V n ⧸ W) = 2 ^ (n - Module.finrank (ZMod 2) W) :=
  ⟨(OrthBasicsAux.orth_basics' W).1, (OrthBasicsAux.orth_basics' W).2,
    (OrthBasicsAux.card_basics W).1, (OrthBasicsAux.card_basics W).2⟩
