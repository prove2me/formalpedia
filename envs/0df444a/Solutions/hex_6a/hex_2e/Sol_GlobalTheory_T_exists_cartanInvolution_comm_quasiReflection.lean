-- Prove2me | solution 1 for GlobalTheory.T.exists_cartanInvolution_comm_quasiReflection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:34:55.385647+00:00
-- url     : https://prove2.me/submissions/0bf328d6-cd49-4671-95a6-956b83d6e1f0

import Mathlib
import Definitions.hex_bc.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanInvolutionCommQuasiReflection
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_aa.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanInvolutionCommQuasiReflectionStatement
import Theorems.hex_e1.hex_71.Thm_GlobalTheory_CartanRefl_exists_cartan_comm_quasiReflection


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.IndefR.Datum
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) ℂ), Gᴴ = G → G.det ≠ 0 → ∀ x : Fin n → ℂ, star x ⬝ᵥ G *ᵥ x ≠ 0 → ∃ s, IsCartanInv G s ∧ ∀ c : ℂ, s * (1 + c • Matrix.vecMulVec x (star x ᵥ* G)) = (1 + c • Matrix.vecMulVec x (star x ᵥ* G)) * s := by
  first | exact @GlobalTheory.CartanRefl.exists_cartan_comm_quasiReflection | exact GlobalTheory.CartanRefl.exists_cartan_comm_quasiReflection | (intros; apply GlobalTheory.CartanRefl.exists_cartan_comm_quasiReflection <;> assumption)
end _root_.GlobalTheory.T
