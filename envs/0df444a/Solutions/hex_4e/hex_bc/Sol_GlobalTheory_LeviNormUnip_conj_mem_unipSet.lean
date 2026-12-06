-- Prove2me | solution 1 for GlobalTheory.LeviNormUnip.conj_mem_unipSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:34:46.996213+00:00
-- url     : https://prove2.me/submissions/4ace67d6-21a5-4b15-a121-761a0f729d86

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_92.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemImLine
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinatesInverse
import Definitions.hex_75.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviNormalizesUnipotentRadical
import Theorems.hex_b5.hex_2a.Thm_GlobalTheory_Mem_VolExists_mat_mul
import Theorems.hex_2d.hex_fc.Thm_GlobalTheory_VolPairExists_mat_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviNormUnip
open GlobalTheory.ThK.UnipDom.Inverse
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.LeviNormUnip
theorem _root_.solution {σ : E →ₐ[F] E} {d d₁ : ℕ} {J : Matrix (Fin d) (Fin d) E} {H' : Plane E d d₁}
    (g : UA σ J) (c c' : AE F E) (M M' : Matrix (Fin d₁) (Fin d₁) (AE F E))
    (hx : mat g *ᵥ incV F H'.x = c • incV F H'.x) (hx' : mat g⁻¹ *ᵥ incV F H'.x = c' • incV F H'.x) (hcc : c' * c = 1)
    (hι : mat g * incM F H'.ι = incM F H'.ι * M) (hι' : mat g⁻¹ * incM F H'.ι = incM F H'.ι * M') (hMM : M * M' = 1)
    (u : UA σ J) (hu : u ∈ unipSet σ J H') : g * u * g⁻¹ ∈ unipSet σ J H' := by
  obtain ⟨hux, huz⟩ := hu
  refine ⟨?_, fun z => ?_⟩
  · rw [mat_mul, mat_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx', Matrix.mulVec_smul, hux,
      Matrix.mulVec_smul, hx, smul_smul, hcc, one_smul]
  · obtain ⟨a, ha⟩ := huz (M' *ᵥ z)
    refine ⟨a * c, ?_⟩
    have h1 : mat g⁻¹ *ᵥ (incM F H'.ι *ᵥ z) = incM F H'.ι *ᵥ (M' *ᵥ z) := by
      rw [Matrix.mulVec_mulVec, hι', ← Matrix.mulVec_mulVec]
    have h2 : mat g *ᵥ (incM F H'.ι *ᵥ (M' *ᵥ z)) = incM F H'.ι *ᵥ z := by
      rw [Matrix.mulVec_mulVec, hι, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (M := M), hMM, Matrix.one_mulVec]
    rw [mat_mul, mat_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, ha, Matrix.mulVec_add, h2,
      Matrix.mulVec_smul, hx, smul_smul]
end GlobalTheory.LeviNormUnip
