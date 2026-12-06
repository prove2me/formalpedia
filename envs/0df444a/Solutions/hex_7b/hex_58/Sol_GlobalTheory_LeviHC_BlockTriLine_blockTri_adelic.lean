-- Prove2me | solution 1 for GlobalTheory.LeviHC.BlockTriLine.blockTri_adelic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:26:33.779866+00:00
-- url     : https://prove2.me/submissions/f27bb245-88ff-4689-83ec-2c17217d2039

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_74.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativeBlockConjugate
import Theorems.hex_41.hex_81.Thm_GlobalTheory_LeviHC_BlockTriLine_entry_conj_exp
import Theorems.hex_a4.hex_d9.Thm_GlobalTheory_LeviHC_BlockTriLine_entry_embArch
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_be.hex_15.Thm_GlobalTheory_MultMem_LinOn_add_smul
import Theorems.hex_f1.hex_27.Thm_GlobalTheory_Orb_IsQuotMeasure_smul_left
import Theorems.hex_2f.hex_78.Thm_GlobalTheory_Orb_IsQuotMeasure_smul_right
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
noncomputable section
open GlobalTheory GlobalTheory.LeviHC GlobalTheory.LeviHC.BlockTriLine
open NormedSpace
namespace GlobalTheory.LeviHC.BlockTriLine
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
    ∀ (m : ℕ) (Q : Matrix (Fin n) (Fin m) E) (R : Matrix (Fin m) (Fin n) E), Q * R = 1 → R * Q = 1 →
    ∀ (b : Fin m → ℕ) (s : ℕ) (w : InfinitePlace F) (τ : EmbOver E w) (Z : Matrix (Fin n) (Fin n) ℂ) (γ : ℝ → GAd σ J),
      IsLineOf σ J τ Z γ → (∀ i j, b j < b i + s → (R.map τ.1 * Z * Q.map τ.1) i j = 0) → ∀ t i j, b j < b i + s →
        (incM F R * (((γ t).1 : GL (Fin n) (AE F E)).1 - 1 : Matrix (Fin n) (Fin n) (AE F E)) * incM F Q : Matrix (Fin m) (Fin m) (AE F E)) i j = 0 ∧
        (incM F R * ((((γ t)⁻¹).1 : GL (Fin n) (AE F E)).1 - 1 : Matrix (Fin n) (Fin n) (AE F E)) * incM F Q : Matrix (Fin m) (Fin m) (AE F E)) i j = 0 := by
  intro F E _ _ _ _ _ σ h n J _ m Q R hQR hRQ b s w τ Z γ hγ hZ t i j hij
  have hQR' : Q.map τ.1 * R.map τ.1 = 1 := by
    rw [← Matrix.map_mul, hQR, Matrix.map_one _ (map_zero _) (map_one _)]
  have hRQ' : R.map τ.1 * Q.map τ.1 = 1 := by
    rw [← Matrix.map_mul, hRQ, Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨y, hy1, hy2⟩ := hγ t
  have hA : GlobalTheory.Orb.archMat σ J τ y⁻¹ = exp ((-t) • Z) := by
    have e1 : GlobalTheory.Orb.archMat σ J τ y⁻¹ * GlobalTheory.Orb.archMat σ J τ y = 1 := by
      rw [← map_mul, inv_mul_cancel, map_one]
    have e2 : exp (t • Z) * exp ((-t) • Z) = 1 := by
      rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl Z).smul_left t).smul_right (-t)), ← add_smul,
        add_neg_cancel, zero_smul, exp_zero]
    calc GlobalTheory.Orb.archMat σ J τ y⁻¹ = GlobalTheory.Orb.archMat σ J τ y⁻¹ * (exp (t • Z) * exp ((-t) • Z)) := by
          rw [e2, Matrix.mul_one]
      _ = (GlobalTheory.Orb.archMat σ J τ y⁻¹ * GlobalTheory.Orb.archMat σ J τ y) * exp ((-t) • Z) := by
          rw [hy2, Matrix.mul_assoc]
      _ = _ := by rw [e1, Matrix.one_mul]
  refine ⟨?_, ?_⟩
  · rw [hy1]
    refine entry_embArch h τ R Q b s y (fun i j hij => ?_) i j hij
    rw [hy2]
    exact entry_conj_exp _ _ hQR' hRQ' b s Z hZ t i j hij
  · rw [hy1, ← map_inv]
    refine entry_embArch h τ R Q b s y⁻¹ (fun i j hij => ?_) i j hij
    rw [hA]
    exact entry_conj_exp _ _ hQR' hRQ' b s Z hZ (-t) i j hij
end GlobalTheory.LeviHC.BlockTriLine
