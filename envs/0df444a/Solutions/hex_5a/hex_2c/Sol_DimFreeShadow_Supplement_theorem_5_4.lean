-- Prove2me | solution 1 for DimFreeShadow.Supplement.theorem_5_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:26:07.976595+00:00
-- url     : https://prove2.me/submissions/e3462696-c4d5-480b-a407-29140481659c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_17.hex_00.Def_ShadowTomography_UpperBound_tensorPow
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_76.hex_65.Def_DimFreeShadow_IsShadowStrategy
import Definitions.hex_dc.hex_6f.Def_DimFreeShadow_gridValue
import Definitions.hex_b9.hex_63.Def_DimFreeShadow_traceDistance
import Theorems.hex_73.hex_5c.Thm_DimFreeShadow_lemma_5_3

section
namespace DimFreeShadow.Dev.Psd

open scoped ComplexOrder
open ShadowTomography.UpperBound (tensorPow)

theorem tensorPow_posSemidef {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ)
    (hρ : ρ.PosSemidef) : ∀ k : ℕ, (tensorPow ρ k).PosSemidef := by
  intro k
  induction k with
  | zero =>
    have : tensorPow ρ 0 = 1 := by
      ext x y; simp [tensorPow, Matrix.one_apply, Subsingleton.elim x y]
    rw [this]; exact Matrix.PosSemidef.one
  | succ k ih =>
    have hk := hρ.kronecker ih
    have : tensorPow ρ (k+1) = (Matrix.kroneckerMap (· * ·) ρ (tensorPow ρ k)).submatrix
        (fun x : Fin (k+1) → n => (x 0, Fin.tail x)) (fun x : Fin (k+1) → n => (x 0, Fin.tail x)) := by
      ext x y
      simp [tensorPow, Matrix.kroneckerMap_apply, Fin.prod_univ_succ, Fin.tail]
    rw [this]
    exact hk.submatrix _
end DimFreeShadow.Dev.Psd

namespace DimFreeShadow.Dev.Psd
open scoped ComplexOrder MatrixOrder

theorem trace_mul_re_nonneg {n : Type} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  have hB0 : (0 : Matrix n n ℂ) ≤ B := Matrix.nonneg_iff_posSemidef.mpr hB
  have hS : (CFC.sqrt B).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hSS : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB0
  have h1 : (A * B).trace = (CFC.sqrt B * A * CFC.sqrt B).trace := by
    conv_lhs => rw [← hSS, ← Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h2 : (CFC.sqrt B * A * CFC.sqrt B).PosSemidef := by
    have := hA.conjTranspose_mul_mul_same (CFC.sqrt B)
    rwa [hS.1.eq] at this
  rw [h1]
  exact (Complex.nonneg_iff.mp h2.trace_nonneg).1
end DimFreeShadow.Dev.Psd
end

section
open scoped ComplexOrder
open ShadowTomography.UpperBound (tensorPow)

namespace DimFreeShadow

theorem chk_theorem_5_4 {d : Type} [Fintype d] [DecidableEq d] {M : ℕ} (E : Fin M → Matrix d d ℂ)
    (hE : ∀ j, QAlgorithms.IsEffect (E j)) (ϵ ε β δ : ℝ) (hϵ : 0 < ϵ) (hϵε : ϵ < ε)
    (hε1 : ε ≤ 1) (hβ : 0 < β) (hβδ : β < δ) (hδ1 : δ < 1) (T : ℕ) (hT : 1 ≤ T) (s : ℝ)
    (hs0 : 0 < s) (hs1 : s ≤ ε - ϵ) (hs2 : s ≤ (δ - β) / T)
    (Fs : Finset (Matrix d d ℂ)) (hFs : ∀ σ ∈ Fs, WildeQIT.IsDensityOperator σ)
    (hnet : ∀ ρ : Matrix d d ℂ, WildeQIT.IsDensityOperator ρ →
      ∃ σ ∈ Fs, traceDistance ρ σ ≤ s)
    (N : Grid M ϵ → Matrix (Fin T → d) (Fin T → d) ℂ) (hN : QAlgorithms.IsPOVM N)
    (hNβ : ∀ σ ∈ Fs, failureProb E N gridValue ϵ σ ≤ β) :
    ∀ ρ : Matrix d d ℂ, WildeQIT.IsDensityOperator ρ →
      failureProb E N gridValue ε ρ ≤ δ := by
  intro ρ hρ
  obtain ⟨σ, hσF, hσd⟩ := hnet ρ hρ
  have hσ := hFs σ hσF
  obtain ⟨h1, -, h3⟩ := DimFreeShadow.lemma_5_3 ρ σ hρ hσ s hσd M E hE
  classical
  set Aev : Finset (Grid M ϵ) :=
    Finset.univ.filter (fun z => ∃ j, ϵ < |gridValue z j - (Matrix.trace (E j * σ)).re|) with hAev
  have h3' := h3 T hT (Grid M ϵ) inferInstance N hN Aev
  have hnn : ∀ (τ : Matrix d d ℂ), WildeQIT.IsDensityOperator τ → ∀ z,
      0 ≤ (Matrix.trace (N z * tensorPow τ T)).re := fun τ hτ z =>
    DimFreeShadow.Dev.Psd.trace_mul_re_nonneg (hN.1 z)
      (DimFreeShadow.Dev.Psd.tensorPow_posSemidef τ hτ.1 T)
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hsT : (T : ℝ) * s ≤ δ - β := by
    have := (le_div_iff₀ hTpos).mp hs2
    linarith
  have hσβ := hNβ σ hσF
  have key : failureProb E N gridValue ε ρ ≤ ∑ z ∈ Aev, (Matrix.trace (N z * tensorPow ρ T)).re := by
    unfold failureProb
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro z _
    split_ifs with hP hQ
    · exact le_rfl
    · exfalso; apply hQ
      obtain ⟨j, hj⟩ := hP
      refine ⟨j, ?_⟩
      have a := h1 j
      have b : |gridValue z j - (Matrix.trace (E j * ρ)).re| ≤
          |gridValue z j - (Matrix.trace (E j * σ)).re| +
            |(Matrix.trace (E j * ρ)).re - (Matrix.trace (E j * σ)).re| := by
        have := abs_sub_le (gridValue z j) (Matrix.trace (E j * σ)).re (Matrix.trace (E j * ρ)).re
        rw [abs_sub_comm (Matrix.trace (E j * σ)).re] at this
        linarith [abs_sub_comm (Matrix.trace (E j * ρ)).re (Matrix.trace (E j * σ)).re]
      linarith
    · exact hnn ρ hρ z
    · exact le_rfl
  have hσfail : ∑ z ∈ Aev, (Matrix.trace (N z * tensorPow σ T)).re ≤ β := by
    have : failureProb E N gridValue ϵ σ = ∑ z ∈ Aev, (Matrix.trace (N z * tensorPow σ T)).re := by
      unfold failureProb; rfl
    linarith
  have := (abs_le.mp h3').2
  linarith
end DimFreeShadow
end
theorem solution : type_of% @DimFreeShadow.chk_theorem_5_4 := @DimFreeShadow.chk_theorem_5_4
