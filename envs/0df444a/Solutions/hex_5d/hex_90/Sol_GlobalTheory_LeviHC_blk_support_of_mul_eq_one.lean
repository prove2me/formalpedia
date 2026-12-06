-- Prove2me | solution 1 for GlobalTheory.LeviHC.blk_support_of_mul_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:55:40.273698+00:00
-- url     : https://prove2.me/submissions/46410686-4334-43f3-a7cb-6492f4dec252

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_d5.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingHyperbolicThird
import Theorems.hex_fa.hex_1b.Thm_GlobalTheory_LeviHC_blk_le_two
import Theorems.hex_6c.hex_73.Thm_GlobalTheory_LeviHC_one_sub_four_mul_ne_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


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
open GlobalTheory GlobalTheory.LeviHC
open Matrix
namespace GlobalTheory.LeviHC
theorem _root_.solution {n₁ : ℕ} {M N : Matrix (Fin (1 + n₁ + 1)) (Fin (1 + n₁ + 1)) ℂ}
    (hM : ∀ i j, blk n₁ i + blk n₁ j ≠ 2 → M i j = 0) (hMN : M * N = 1) :
    ∀ i j, blk n₁ i + blk n₁ j ≠ 2 → N i j = 0 := by
  obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin (1 + n₁ + 1)) (Fin (1 + n₁ + 1)) ℂ, D = diagonal fun i => (2 : ℂ) ^ blk n₁ i :=
    ⟨_, rfl⟩
  obtain ⟨Di, hDi⟩ : ∃ D : Matrix (Fin (1 + n₁ + 1)) (Fin (1 + n₁ + 1)) ℂ, D = diagonal fun i => (2⁻¹ : ℂ) ^ blk n₁ i :=
    ⟨_, rfl⟩
  have hDDi : D * Di = 1 := by
    rw [hD, hDi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; rw [← mul_pow]; norm_num
  have hMDi : M * Di = (4⁻¹ : ℂ) • (D * M) := by
    ext i j
    rw [hD, hDi, mul_diagonal, Matrix.smul_apply, diagonal_mul, smul_eq_mul]
    by_cases h : blk n₁ i + blk n₁ j = 2
    · have e : (2 : ℂ) ^ blk n₁ i = 4 * 2⁻¹ ^ blk n₁ j := by
        have : (2 : ℂ) ^ blk n₁ i * 2 ^ blk n₁ j = 4 := by rw [← pow_add, h]; norm_num
        rw [← this, mul_assoc, ← mul_pow]; norm_num
      rw [e]; ring
    · rw [hM i j h]; ring
  have hNM : N * M = 1 := mul_eq_one_comm.1 hMN
  have h1 : M * ((4 : ℂ) • (Di * N * Di)) = 1 := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hMDi, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
      Matrix.mul_assoc D M N, hMN, Matrix.mul_one, hDDi]
    norm_num
  have key : N = (4 : ℂ) • (Di * N * Di) := by
    calc N = N * (M * ((4 : ℂ) • (Di * N * Di))) := by rw [h1, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, hNM, Matrix.one_mul]
  intro i j hij
  have e := congrFun (congrFun key i) j
  rw [Matrix.smul_apply, hDi, mul_diagonal, diagonal_mul, smul_eq_mul] at e
  have h0 : (1 - 4 * (2⁻¹ : ℂ) ^ (blk n₁ i + blk n₁ j)) * N i j = 0 := by
    rw [pow_add]; linear_combination e
  exact (mul_eq_zero.1 h0).resolve_left (one_sub_four_mul_ne_zero (blk_le_two n₁ i) (blk_le_two n₁ j) hij)
end GlobalTheory.LeviHC
