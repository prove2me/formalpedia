-- Prove2me | solution 1 for GlobalTheory.AlmostEt.LevDer.le_ker_sqEv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:50:52.29906+00:00
-- url     : https://prove2.me/submissions/1cee73e7-a94d-4207-85d4-bbc3d3023509

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_8a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerEmbeddingInjectiveStatement
import Definitions.hex_7c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationTowerLevelAlgebraPrescribed
import Theorems.hex_11.hex_f6.Thm_GlobalTheory_AlmostEt_LevDer_sqEv_C
import Theorems.hex_ae.hex_2e.Thm_GlobalTheory_AlmostEt_LevDer_sqEv_X
import Theorems.hex_69.hex_11.Thm_GlobalTheory_AlmostEt_LevDer_pow_inl_add_inr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.LevDer
open Polynomial TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.AlmostEt.LevDer
theorem _root_.solution (T : Tower p Ω) (n : ℕ) {M : Type} [AddCommGroup M]
    [Module (integralClosure (O0 p) Ω) M] [Module (integralClosure (O0 p) Ω)ᵐᵒᵖ M]
    [IsCentralScalar (integralClosure (O0 p) Ω) M] (μ ν : M)
    (hμ : (Polynomial.aeval (zS T n) (Polynomial.derivative (Polynomial.cyclotomic (p ^ n) (O0 p)))) • μ = 0)
    (hν : ((p : (integralClosure (O0 p) Ω)) ^ n * qS T n ^ (p ^ n - 1)) • ν = 0) :
    towerIdeal p n ≤ RingHom.ker (sqEv (A := O0 p) (zS T n) (qS T n) μ ν) := by
  rw [towerIdeal, Ideal.span_le]
  rintro b (rfl | rfl)
  · rw [SetLike.mem_coe, RingHom.mem_ker, sqEv_C, aeval_cyc, ← aeval_def, hμ, inl_zero, inr_zero,
      add_zero]
  · rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_pow, sqEv_X, sqEv_C, pow_inl_add_inr,
      Nat.cast_pow, hν, qS_pow]
    simp
end GlobalTheory.AlmostEt.LevDer
