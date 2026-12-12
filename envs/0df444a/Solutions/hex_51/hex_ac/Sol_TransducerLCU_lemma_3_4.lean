-- Prove2me | solution 1 for TransducerLCU.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-12-12T19:39:25.980743+00:00
-- url     : https://prove2.me/submissions/e4c8d21a-1394-4155-852e-ff66429fcf84

import Mathlib
import Definitions.hex_a9.hex_b1.Def_TransducerLCU_Transducer
import Definitions.hex_e8.hex_a0.Def_TransducerLCU_FiniteReuse

open Matrix
open TransducerLCU

theorem solution {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (V : Matrix ι ι ℂ) (Γ : Matrix κ ι ℂ)
    (hS : IsTransducer S V Γ) (N : ℕ) (hN : 1 ≤ N) :
    V - reuseP S N = eBlock S * reuseG (tBlock S) N * Γ := by
  classical
  have hpub : dBlock S + eBlock S * Γ = V := by
    ext i j
    have h := congrFun (congrFun hS.2 (Sum.inl i)) j
    simpa [dBlock, eBlock, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.one_apply,
      mul_ite, Finset.sum_ite_eq'] using h
  have hpriv : bBlock S + tBlock S * Γ = Γ := by
    ext i j
    have h := congrFun (congrFun hS.2 (Sum.inr i)) j
    simpa [bBlock, tBlock, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.one_apply,
      mul_ite, Finset.sum_ite_eq'] using h
  let z : ℂ := (Real.sqrt N : ℂ)⁻¹
  have hq (j : ℕ) : reuseQ S N j = z • (Γ - tBlock S ^ j * Γ) := by
    induction j with
    | zero => simp [reuseQ]
    | succ j ih =>
      change z • bBlock S + tBlock S * reuseQ S N j = _
      rw [ih, Matrix.mul_smul, ← smul_add, Matrix.mul_sub, ← add_sub_assoc, hpriv]
      rw [pow_succ', Matrix.mul_assoc]
  have ho (j : ℕ) : reuseO S N j = z • (V - eBlock S * (tBlock S ^ j * Γ)) := by
    change z • dBlock S + eBlock S * reuseQ S N j = _
    rw [hq, Matrix.mul_smul, ← smul_add, Matrix.mul_sub, ← add_sub_assoc, hpub]
  have hz : z * z = (N : ℂ)⁻¹ := by
    dsimp [z]
    rw [← _root_.mul_inv_rev, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    rfl
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hc : ((N : ℂ)⁻¹) • (N • V) = V := by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hN0, one_smul]
  change V - z • ∑ j ∈ Finset.range N, reuseO S N j = _
  simp_rw [ho]
  rw [← Finset.smul_sum, smul_smul, hz, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, smul_sub, hc, sub_sub_cancel]
  unfold reuseG
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc
    (∑ j ∈ Finset.range N, eBlock S * (tBlock S ^ j * Γ)) =
        (∑ j ∈ Finset.range N, eBlock S * tBlock S ^ j) * Γ := by
      rw [Matrix.sum_mul]
      exact Finset.sum_congr rfl fun j _ => (Matrix.mul_assoc _ _ _).symm
    _ = _ := by rw [Matrix.mul_sum]
