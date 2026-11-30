-- Prove2me | solution 1 for GlobalTheory.T.levi_whittaker_eq_one_of_cuspidal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:19:36.077343+00:00
-- url     : https://prove2.me/submissions/a9cbe4d7-d97a-4817-a690-70dcc58371da

import Mathlib
import Definitions.hex_77.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviWhittakerEqOneOfCuspidal
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_89.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviWhittakerEqOneOfCuspidalStatement
import Theorems.hex_a9.hex_4c.Thm_GlobalTheory_BlockDecompositionExistence_leviWh_eq_one
import Theorems.hex_09.hex_62.Thm_GlobalTheory_FinGL_LeviWh_leviWh_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FinGL Formalism.L2.DIV Module
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ), ψ ≠ 1 → ∀ (r : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (b : Fin r → ℕ) (σ : Representation ℂ (blockTri (κ := F) b) V), IsCuspDatum b σ → leviWh ψ b σ = 1 := by
  first | exact @GlobalTheory.FinGL.LeviWh.leviWh_eq_one | exact GlobalTheory.FinGL.LeviWh.leviWh_eq_one | (intros; apply GlobalTheory.FinGL.LeviWh.leviWh_eq_one <;> assumption)
end _root_.GlobalTheory.T
