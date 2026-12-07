-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DualHol.Coord.coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:47:51.143568+00:00
-- url     : https://prove2.me/submissions/7ecbdedc-e8fe-4567-9dc8-3019ca5723aa

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_97.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualWhittakerIwasawaCoordinates
import Theorems.hex_07.hex_a5.Thm_GlobalTheory_CompanionTheory_DualHol_Coord_em_mul
import Theorems.hex_a4.hex_87.Thm_P2M_GlobalTheory_CompanionTheory_DualHol_Coord_tinv_mul__19f0c142f815
import Theorems.hex_10.hex_84.Thm_P2M_GlobalTheory_CompanionTheory_DualHol_Coord_tinv_mem__aa260db18345
import Theorems.hex_a2.hex_2d.Thm_GlobalTheory_CompanionTheory_DualHol_Coord_long_weyl2_mem_integral_GL
import Theorems.hex_1b.hex_91.Thm_GlobalTheory_CompanionTheory_DualHol_Coord_long_weyl3_mem_integral_GL
import Theorems.hex_b0.hex_9a.Thm_GlobalTheory_CompanionTheory_DualHol_Coord_em_mem
import Theorems.hex_a1.hex_2f.Thm_GlobalTheory_CompanionTheory_DualHol_Coord_long_weyl3_mul_transpose_inv_embed_diag
import Theorems.hex_a9.hex_d7.Thm_GlobalTheory_CompanionTheory_DualHol_Coord_long_weyl2_mul_transpose_inv_diag_pair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualHol GlobalTheory.CompanionTheory.DualHol.Coord
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.DualHol.Coord
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (a b : Fˣ) (k : GL (Fin 2) F), k ∈ GLnLocal.integralGL F 2 → ∃ k₃ ∈ GLnLocal.integralGL F 3, ∃ k₂ ∈ GLnLocal.integralGL F 2, (∀ W : GL (Fin 3) F → ℂ, GL2LocalData.dW3 W (GL2LocalData.em (dg2 (a * b) b * k)) = W (dg 1 b⁻¹ (a * b)⁻¹ * k₃)) ∧ (∀ W' : GL (Fin 2) F → ℂ, GL2LocalData.dW2 W' (dg2 (a * b) b * k) = W' (dg2 b⁻¹ (a * b)⁻¹ * k₂)) := by
  intro F _ _ _ _ a b k hk
  refine ⟨GL2LocalData.w3 * GL2LocalData.tinv (GL2LocalData.em k), mul_mem long_weyl3_mem_integral_GL (tinv_mem' (em_mem hk)),
    GL2LocalData.w2 * GL2LocalData.tinv k, mul_mem long_weyl2_mem_integral_GL (tinv_mem' hk), fun W => ?_, fun W' => ?_⟩
  · show W (GL2LocalData.w3 * GL2LocalData.tinv (GL2LocalData.em (dg2 (a * b) b * k))) = _
    rw [em_mul, tinv_mul', ← mul_assoc, long_weyl3_mul_transpose_inv_embed_diag, mul_assoc]
  · show W' (GL2LocalData.w2 * GL2LocalData.tinv (dg2 (a * b) b * k)) = _
    rw [tinv_mul', ← mul_assoc, long_weyl2_mul_transpose_inv_diag_pair, mul_assoc]
end GlobalTheory.CompanionTheory.DualHol.Coord
