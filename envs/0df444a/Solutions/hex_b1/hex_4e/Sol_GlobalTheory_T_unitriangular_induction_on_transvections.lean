-- Prove2me | solution 1 for GlobalTheory.T.unitriangular_induction_on_transvections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T20:37:45.798938+00:00
-- url     : https://prove2.me/submissions/9c21d3eb-c8bf-4789-aa3e-eab1173772af

import Mathlib
import Definitions.hex_3f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitriangularInductionTransvection
import Definitions.hex_e3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitriangularInductionTransvectionStatement
import Theorems.hex_72.hex_c6.Thm_GlobalTheory_unitriangular_induction_transvection


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (P : GL (Fin n) ℂ → Prop), P 1 → (∀ A B, P A → P B → P (A * B)) → (∀ (i j : Fin n), i < j → ∀ (s : ℂ) (B : GL (Fin n) ℂ), B.val = transvection i j s → P B) → ∀ U : GL (Fin n) ℂ, U.val.BlockTriangular id → (∀ i, U.val i i = 1) → P U := by
  first | exact @GlobalTheory.unitriangular_induction_transvection | exact GlobalTheory.unitriangular_induction_transvection | (intros; apply GlobalTheory.unitriangular_induction_transvection <;> assumption)
end _root_.GlobalTheory.T
