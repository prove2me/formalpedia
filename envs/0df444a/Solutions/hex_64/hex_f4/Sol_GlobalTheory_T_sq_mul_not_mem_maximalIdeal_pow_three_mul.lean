-- Prove2me | solution 1 for GlobalTheory.T.sq_mul_not_mem_maximalIdeal_pow_three_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:31:38.81398+00:00
-- url     : https://prove2.me/submissions/26ef1b24-de81-4b48-ad33-431b0779afa7

import Mathlib
import Definitions.hex_90.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SqMulNotMemMaximalIdealPowThreeMul
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_9f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SqMulNotMemMaximalIdealPowThreeMulStatement
import Theorems.hex_79.hex_5a.Thm_GlobalTheory_PMon_Ram_sq_mul_not_mem_maxIdeal_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (p e : ℕ) (c : ℤ), p.Prime → 0 < e → OrdIs F p e → ¬ (p : ℤ) ∣ c → ∀ w ∈ 𝓂[F] ^ (3 * e), ((w : 𝒪[F]) : F) ≠ (p : F) ^ 2 * (c : F) := by
  first | exact @GlobalTheory.PMon.Ram.sq_mul_not_mem_maxIdeal_pow | exact GlobalTheory.PMon.Ram.sq_mul_not_mem_maxIdeal_pow | (intros; apply GlobalTheory.PMon.Ram.sq_mul_not_mem_maxIdeal_pow <;> assumption)
end _root_.GlobalTheory.T
