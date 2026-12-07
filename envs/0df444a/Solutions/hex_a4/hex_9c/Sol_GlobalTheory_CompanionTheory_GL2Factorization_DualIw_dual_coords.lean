-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2Factorization.DualIw.dual_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:16:29.933947+00:00
-- url     : https://prove2.me/submissions/e4abe0db-ef77-46a7-9b23-d224cf75aa4a

import Mathlib
import Definitions.hex_69.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_CasselmanShalikaStandardVector
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_b7.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePowerWeightUnits
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_49.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Weyl3TransposeInvEmbeddingIwasawa
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_CompanionTheory_GL2Factorization_DualIw_emR_mul
import Theorems.hex_d5.hex_5a.Thm_GlobalTheory_CompanionTheory_GL2Factorization_DualIw_tinvR_mul
import Theorems.hex_4d.hex_2f.Thm_GlobalTheory_CompanionTheory_GL2Factorization_DualIw_tinvR_of_orthogonal
import Theorems.hex_fa.hex_c0.Thm_GlobalTheory_CompanionTheory_GL2Factorization_DualIw_emR_orthogonal
import Theorems.hex_45.hex_5b.Thm_GlobalTheory_CompanionTheory_GL2Factorization_DualIw_weyl3_mul_embedding_mem_orthogonal
import Theorems.hex_fa.hex_33.Thm_GlobalTheory_CompanionTheory_GL2Factorization_DualIw_dg_mul_dg
import Theorems.hex_da.hex_c5.Thm_GlobalTheory_CompanionTheory_GL2Factorization_DualIw_weyl3_transposeInv_embedding_diagonal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md KA lc)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory.CompanionTheory.GL2Factorization
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Factorization GlobalTheory.CompanionTheory.GL2Factorization.DualIw
namespace GlobalTheory.CompanionTheory.GL2Factorization.DualIw
theorem _root_.solution : ∀ (a b : ℝˣ) (k : GL (Fin 2) ℝ), k.val * k.valᵀ = 1 → ∃ o ∈ O3,
    GL2LocalData.w3R * GL2LocalData.tinvR (GL2LocalData.emR (dg2 (a * b) b * k)) =
      dg (a * b)⁻¹ (a * b)⁻¹ (a * b)⁻¹ * (dg (b * a) a 1 * o) := by
  intro a b k hk
  refine ⟨GL2LocalData.w3R * GL2LocalData.emR k, weyl3_mul_embedding_mem_orthogonal k hk, ?_⟩
  have h3 : (a * b)⁻¹ * (b * a) = 1 := by rw [mul_comm b a, inv_mul_cancel]
  have h4 : (a * b)⁻¹ * a = b⁻¹ := by rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  rw [emR_mul, tinvR_mul, tinvR_of_orthogonal _ (emR_orthogonal k hk), ← mul_assoc,
    weyl3_transposeInv_embedding_diagonal, ← mul_assoc, dg_mul_dg, h3, h4, mul_one, mul_assoc]
end GlobalTheory.CompanionTheory.GL2Factorization.DualIw
