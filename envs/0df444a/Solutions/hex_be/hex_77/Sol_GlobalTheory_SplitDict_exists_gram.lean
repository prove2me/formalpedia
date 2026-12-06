-- Prove2me | solution 1 for GlobalTheory.SplitDict.exists_gram
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:55:27.989834+00:00
-- url     : https://prove2.me/submissions/3549e06b-3455-451a-acb9-efaa77333e8e

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_cb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockOfMatrix
import Definitions.hex_07.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeInertPlaceSelfDual
import Definitions.hex_43.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAdelicLatticeAtFinitePlaceIffInert
import Definitions.hex_93.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticUnramifiedIffInertOrSplit
import Definitions.hex_60.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalDictionarySplitPlace
import Theorems.hex_da.hex_13.Thm_GlobalTheory_InertSelfDual_det_ne_zero_of_skew
import Theorems.hex_21.hex_a0.Thm_GlobalTheory_InertSelfDual_exists_formFrame
import Theorems.hex_31.hex_d3.Thm_GlobalTheory_SplitDict_apply_mem_splitLat
import Theorems.hex_fc.hex_b8.Thm_GlobalTheory_SplitDict_col_mem
import Theorems.hex_35.hex_ee.Thm_GlobalTheory_SplitDict_pairing_mem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.UG (bc stabGL GLint princ cT)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {v : HeightOneSpectrum (𝓞 F)}
section Level
variable {τ : E →ₐ[F] Fv F v} {L : Submodule (𝓞 E) (Fin n → E)} {β : GL (Fin n) (Fv F v)}
omit [NumberField E]
end Level
end GlobalTheory.AdelicU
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
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.SplitDict
open GlobalTheory.InertLocField GlobalTheory.InertSelfDual
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution {σ : E →ₐ[F] E} {B : Base F E} (hB : B.IsGood σ) {d r s : ℕ} {W : Spc F E d}
    (hW : W.IsSkew σ B r s) {v : Pl F} (hu : PsiUnr B.ψ v) (τ : E →ₐ[F] Fv F v) {b₁ b₂ : GL (Fin d) (Fv F v)}
    (h₁ : IsSplitBasis τ W.L b₁) (h₂ : IsSplitBasis (τ.comp σ) W.L b₂) :
    ∃ S : Matrix (Fin d) (Fin d) (v.adicCompletionIntegers F), IsUnit S.det ∧
      S.map (fun x => (x : Fv F v)) = b₁.1ᵀ * W.J.map τ * b₂.1 := by
  obtain ⟨k, S, T, hS, hT, hTS⟩ := exists_formFrame σ W.J (det_ne_zero_of_skew σ B hW) W.L hW.lat
    (fun y hy => (hW.dual y).2 fun x hx o => by
      obtain ⟨r, hr⟩ := hy x hx
      rw [← hr]
      exact Algebra.isIntegral_trace ((RingOfIntegers.isIntegral_coe o).mul (RingOfIntegers.isIntegral_coe r)))
  have hG : ∀ i j, (b₁.1ᵀ * W.J.map τ * b₂.1) i j ∈ v.adicCompletionIntegers F := fun i j => by
    rw [Matrix.mul_assoc]
    exact pairing_mem hB hW hu τ (col_mem h₁ i) (col_mem h₂ j)
  have hA : ∀ i j, ((b₂⁻¹).1 * S.map (τ.comp σ)) i j ∈ v.adicCompletionIntegers F := fun i j =>
    h₂.mem_iff.1 (apply_mem_splitLat _ (hS j)) i
  have hC : ∀ i j, ((b₁⁻¹).1 * T.map τ) i j ∈ v.adicCompletionIntegers F := fun i j =>
    h₁.mem_iff.1 (apply_mem_splitLat _ (hT j)) i
  have hH : ∀ i j, (((b₂⁻¹).1 * S.map (τ.comp σ)) * ((b₁⁻¹).1 * T.map τ)ᵀ) i j ∈ v.adicCompletionIntegers F :=
    fun i j => sum_mem fun l _ => mul_mem (hA i l) (hC j l)
  have e1 : W.J.map τ * S.map (τ.comp σ) * (T.map τ)ᵀ = 1 := by
    have e0 : W.J * S.map σ * Tᵀ = 1 := by
      rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose, hTS, Matrix.transpose_one]
    have := congrArg (fun M => Matrix.map M (τ : E →+* Fv F v)) e0
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at this
    exact this
  have e2 : (b₁.1ᵀ * W.J.map τ * b₂.1) * (((b₂⁻¹).1 * S.map (τ.comp σ)) * ((b₁⁻¹).1 * T.map τ)ᵀ) = 1 := by
    calc _ = b₁.1ᵀ * (W.J.map τ * (b₂.1 * (b₂⁻¹).1) * S.map (τ.comp σ) * (T.map τ)ᵀ) * ((b₁⁻¹).1)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by
          rw [Units.mul_inv, Matrix.mul_one, e1, Matrix.mul_one, ← Matrix.transpose_mul, Units.inv_mul,
            Matrix.transpose_one]
  refine ⟨Matrix.of fun i j => ⟨_, hG i j⟩, ?_, rfl⟩
  refine Matrix.isUnit_det_of_right_inverse (B := Matrix.of fun i j => ⟨_, hH i j⟩) ?_
  refine Matrix.map_injective (v.adicCompletionIntegers F).subtype_injective ?_
  simp only
  rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  exact e2
