-- Prove2me | solution 1 for PositivityTheory.KRealA.i_frameex
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:31:27.610421+00:00
-- url     : https://prove2.me/submissions/ab9dc349-f314-4d49-9fe9-9f65c485210e

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_c2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIrreducibleModules
import Definitions.hex_ef.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyFinitePiTensorSumOfFactorOperators
import Definitions.hex_65.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakExponentialActionOnFockVectors
import Definitions.hex_fc.hex_1b.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_KRealAsmOne
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_17.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_EvIHalfTrace
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
import Definitions.hex_86.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFrame
import Definitions.hex_1c.hex_07.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLParity
import Definitions.hex_14.hex_71.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_PolRange
import Definitions.hex_6e.hex_b9.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_KRealAsm
import Theorems.hex_76.hex_2b.Thm_PositivityTheory_RL_Frame_Jm_eq
import Theorems.hex_86.hex_46.Thm_PositivityTheory_RL_Frame_blocks_eq
import Theorems.hex_ff.hex_45.Thm_PositivityTheory_RL_Frame_card_neg
import Theorems.hex_35.hex_1f.Thm_PositivityTheory_RL_Frame_card_pos
import Theorems.hex_d5.hex_36.Thm_PositivityTheory_RL_Frame_diag_ex
import Theorems.hex_e7.hex_52.Thm_PositivityTheory_RL_Frame_quad_diag
import Theorems.hex_f7.hex_37.Thm_PositivityTheory_RL_Frame_sg_sq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open scoped Matrix ComplexOrder MatrixOrder
open Formalism.BasicNotions.TH GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace PositivityTheory.RL.Frame
theorem inertia_le {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (d : α → ℝ) (e : β → ℝ)
    (G : Matrix β α ℂ) (h : Gᴴ * Matrix.diagonal (fun b => (e b : ℂ)) * G = Matrix.diagonal (fun a => (d a : ℂ))) :
    Fintype.card {a // 0 < d a} ≤ Fintype.card {b // 0 < e b} := by
  classical
  let ext : ({a // 0 < d a} → ℂ) →ₗ[ℂ] (α → ℂ) :=
    { toFun := fun v a => if h : 0 < d a then v ⟨a, h⟩ else 0
      map_add' := by
        intro v w; funext a; by_cases h : 0 < d a <;> simp [h]
      map_smul' := by
        intro c v; funext a; by_cases h : 0 < d a <;> simp [h] }
  let f : ({a // 0 < d a} → ℂ) →ₗ[ℂ] ({b // 0 < e b} → ℂ) :=
    (LinearMap.funLeft ℂ ℂ Subtype.val) ∘ₗ G.mulVecLin ∘ₗ ext
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hw : ∀ b, 0 < e b → (G *ᵥ ext v) b = 0 := fun b hb => congrFun hv ⟨b, hb⟩
    have h1 : star (ext v) ⬝ᵥ (Matrix.diagonal (fun a => (d a : ℂ))) *ᵥ ext v =
        star (G *ᵥ ext v) ⬝ᵥ (Matrix.diagonal (fun b => (e b : ℂ))) *ᵥ (G *ᵥ ext v) := by
      rw [← h, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [quad_diag, quad_diag, Complex.ofReal_inj] at h1
    have h2 : ∑ b, e b * Complex.normSq ((G *ᵥ ext v) b) ≤ 0 := by
      refine Finset.sum_nonpos fun b _ => ?_
      by_cases hb : 0 < e b
      · simp [hw b hb]
      · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hb) (Complex.normSq_nonneg _)
    have h3 : ∀ a ∈ Finset.univ, 0 ≤ d a * Complex.normSq (ext v a) := by
      intro a _
      by_cases ha : 0 < d a
      · exact mul_nonneg ha.le (Complex.normSq_nonneg _)
      · simp [ext, ha]
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg h3).mp (le_antisymm (h1 ▸ h2) (Finset.sum_nonneg h3))
    funext a
    have h5 := h4 a.1 (Finset.mem_univ _)
    rcases mul_eq_zero.mp h5 with h6 | h6
    · exact absurd h6 a.2.ne'
    · have h7 := Complex.normSq_eq_zero.mp h6
      simpa [ext, a.2] using h7
  simpa using LinearMap.finrank_le_finrank_of_injective hf
end PositivityTheory.RL.Frame
end
end
section
noncomputable section
open scoped Matrix ComplexOrder MatrixOrder
open Formalism.BasicNotions.TH GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace PositivityTheory.RL.Frame
theorem frame_conj {n r s : ℕ} (hn : r + s = n) (M φ : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n) (Fin r ⊕ Fin s) ℂ)
    (hB : Bᴴ * M * B = Matrix.diagonal (fun a => (sg r s a : ℂ))) (hφ : φ * φ = 1) (hiso : φᴴ * M * φ = M)
    (hpos : ∀ x : Fin n → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ (φᴴ * M) *ᵥ x).re) :
    ∃ C : Matrix (Fin n) (Fin r ⊕ Fin s) ℂ, Cᴴ * M * C = Matrix.diagonal (fun a => (sg r s a : ℂ)) ∧
      (∃ C' : Matrix (Fin r ⊕ Fin s) (Fin n) ℂ, C * C' = 1) ∧ φ * C = C * Matrix.diagonal (fun a => (sg r s a : ℂ)) := by
  classical
  have hcard : Fintype.card (Fin r ⊕ Fin s) = Fintype.card (Fin n) := by simp [hn]
  have hinv : ∀ C : Matrix (Fin n) (Fin r ⊕ Fin s) ℂ, Cᴴ * M * C = Matrix.diagonal (fun a => (sg r s a : ℂ)) →
      ∃ C' : Matrix (Fin r ⊕ Fin s) (Fin n) ℂ, C * C' = 1 := by
    intro C hC
    refine ⟨Matrix.diagonal (fun a => (sg r s a : ℂ)) * Cᴴ * M, ?_⟩
    rw [← Matrix.mul_eq_one_comm_of_card_eq _ _ _ hcard]
    calc _ = Matrix.diagonal (fun a => (sg r s a : ℂ)) * (Cᴴ * M * C) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hC, sg_sq]
  obtain ⟨B', hB'⟩ := hinv B hB
  have hMe : M = B'ᴴ * Matrix.diagonal (fun a => (sg r s a : ℂ)) * B' := by
    rw [← hB]
    calc M = (B * B')ᴴ * M * (B * B') := by rw [hB', Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have hM : M.IsHermitian := by
    rw [hMe]
    refine Matrix.isHermitian_conjTranspose_mul_mul _ ?_
    rw [Matrix.isHermitian_diagonal_iff]
    intro a
    simp [IsSelfAdjoint]
  have hN : φᴴ * M = M * φ := by
    calc φᴴ * M = φᴴ * M * (φ * φ) := by rw [hφ, Matrix.mul_one]
      _ = M * φ := by rw [← Matrix.mul_assoc, hiso]
  have hNH : (M * φ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hM.eq, hN]
  have hPD : (M * φ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hNH fun x hx => ?_
    have h1 := hpos x hx
    rw [hN] at h1
    rw [Complex.pos_iff]
    refine ⟨h1, ?_⟩
    have h2 := hNH.im_star_dotProduct_mulVec_self x
    simpa using h2.symm
  obtain ⟨C, d, hd, hC, hφC⟩ := diag_ex M φ hM hφ hPD
  have hG : (B' * C)ᴴ * Matrix.diagonal (fun a => (sg r s a : ℂ)) * (B' * C) = Matrix.diagonal (fun i => (d i : ℂ)) := by
    rw [← hC, Matrix.conjTranspose_mul]
    conv_rhs => rw [hMe]
    simp only [Matrix.mul_assoc]
  have hp : Fintype.card {i // 0 < d i} ≤ r := (inertia_le d _ _ hG).trans (card_pos r s)
  have hG' : (B' * C)ᴴ * Matrix.diagonal (fun a => ((-sg r s a : ℝ) : ℂ)) * (B' * C) =
      Matrix.diagonal (fun i => ((-d i : ℝ) : ℂ)) := by
    have e1 : Matrix.diagonal (fun a => ((-sg r s a : ℝ) : ℂ)) = -Matrix.diagonal (fun a => (sg r s a : ℂ)) := by
      rw [Matrix.diagonal_neg]; simp
    have e2 : Matrix.diagonal (fun i => ((-d i : ℝ) : ℂ)) = -Matrix.diagonal (fun i => (d i : ℂ)) := by
      rw [Matrix.diagonal_neg]; simp
    rw [e1, e2, Matrix.mul_neg, Matrix.neg_mul, hG]
  have hq0 : Fintype.card {i // 0 < -d i} ≤ s := (inertia_le (fun i => -d i) (fun a => -sg r s a) _ hG').trans (card_neg r s)
  have hq : Fintype.card {i // ¬ 0 < d i} ≤ s := by
    refine le_trans (le_of_eq (Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_))) hq0
    rcases hd i with h | h <;> simp [h]
  have hsum : Fintype.card {i // 0 < d i} + Fintype.card {i // ¬ 0 < d i} = n := by
    rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl fun i => 0 < d i), Fintype.card_fin]
  have hp' : Fintype.card (Fin r) = Fintype.card {i // 0 < d i} := by rw [Fintype.card_fin]; omega
  have hq' : Fintype.card (Fin s) = Fintype.card {i // ¬ 0 < d i} := by rw [Fintype.card_fin]; omega
  let e : Fin r ⊕ Fin s ≃ Fin n :=
    (Equiv.sumCongr (Fintype.equivOfCardEq hp') (Fintype.equivOfCardEq hq')).trans (Equiv.sumCompl fun i => 0 < d i)
  have he : ∀ a, d (e a) = sg r s a := by
    rintro (a | a)
    · have h1 : 0 < d (e (.inl a)) := (Fintype.equivOfCardEq hp' a).2
      rcases hd (e (.inl a)) with h | h
      · simpa [sg] using h
      · rw [h] at h1; linarith
    · have h1 : ¬ 0 < d (e (.inr a)) := (Fintype.equivOfCardEq hq' a).2
      rcases hd (e (.inr a)) with h | h
      · rw [h] at h1; simp at h1
      · simpa [sg] using h
  have hde : (Matrix.diagonal (fun i => (d i : ℂ))).submatrix e e = Matrix.diagonal (fun a => (sg r s a : ℂ)) := by
    rw [Matrix.submatrix_diagonal_equiv]
    congr 1
    funext a
    simp [he]
  have hC2 : (C.submatrix id e)ᴴ * M * C.submatrix id e = Matrix.diagonal (fun a => (sg r s a : ℂ)) := by
    rw [← hde, ← hC]
    ext a b
    simp [Matrix.mul_apply]
  refine ⟨C.submatrix id e, hC2, hinv _ hC2, ?_⟩
  ext i a
  have h1 := congrFun (congrFun hφC i) (e a)
  rw [Matrix.mul_diagonal] at h1 ⊢
  rw [← he]
  exact h1
end PositivityTheory.RL.Frame
end
end
section
noncomputable section
open scoped Matrix ComplexOrder MatrixOrder
open Formalism.BasicNotions.TH GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace PositivityTheory.RL
open _root_.PositivityTheory.RL.Frame
theorem frameEx : GlobalTheory.RealLift.FrameEx := by
  rintro n r s M θ ⟨hn, B, hB⟩ ⟨hθ, hiso, hpos⟩
  have ct : ∀ {α β : Type} (X : Matrix α β ℂ), (X.map star)ᴴ = Xᵀ := by
    intro α β X; ext i j; simp
  have mm : ∀ {α β : Type} (X : Matrix α β ℂ), (X.map star).map star = X := by
    intro α β X; ext i j; simp
  have mul : ∀ {α β γ : Type} [Fintype β] (X : Matrix α β ℂ) (Y : Matrix β γ ℂ),
      (X * Y).map star = X.map star * Y.map star := by
    intro α β γ _ X Y
    exact Matrix.map_mul (f := starRingEnd ℂ)
  have one : (1 : Matrix (Fin n) (Fin n) ℂ).map star = 1 := Matrix.map_one _ (star_zero _) (star_one _)
  obtain ⟨C, hC, ⟨C', hC'⟩, hφ⟩ := frame_conj hn M (θ.map star) (B.map star) (by rw [ct, hB, blocks_eq])
    (by rw [← mul, hθ, one]) (by rw [ct, hiso]) (by
      intro x hx
      have h1 := hpos (star x) (by simpa using hx)
      rw [star_star, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec] at h1
      rw [ct]
      exact h1)
  refine ⟨C.map star, ⟨?_, C'.map star, ?_⟩, ?_⟩
  · rw [← ct, mm, hC, Jm_eq]
  · rw [← mul, hC', one]
  · have h1 := congrArg (fun X => Matrix.map X star) hφ
    simp only [mul, mm] at h1
    rw [h1, Jm_eq]
    congr 1
    ext a b
    by_cases h : a = b <;> simp [h]
end PositivityTheory.RL
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open PositivityTheory PositivityTheory.KRealA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution : GlobalTheory.RealLift.FrameEx := by
  exact PositivityTheory.RL.frameEx
