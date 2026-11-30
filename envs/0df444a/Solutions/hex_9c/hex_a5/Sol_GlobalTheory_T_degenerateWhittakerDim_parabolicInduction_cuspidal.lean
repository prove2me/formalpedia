-- Prove2me | solution 1 for GlobalTheory.T.degenerateWhittakerDim_parabolicInduction_cuspidal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:20:43.303492+00:00
-- url     : https://prove2.me/submissions/d2289ba2-d6eb-4ab1-a0cd-1e59116229e9

import Mathlib
import Definitions.hex_f4.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerateWhittakerDimParabolicInductionCuspidal
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_35.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerateWhittakerDimParabolicInductionCuspidalStatement
import Theorems.hex_84.hex_5c.Thm_GlobalTheory_FinGL_WhCutInd_degenerateWhittakerDim_parabolicInduction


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
theorem _root_.solution : ∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ), ψ ≠ 1 → ∀ (r : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (b : Fin r → ℕ) (σ : Representation ℂ (blockTri (κ := F) b) V), IsCuspDatum b σ → ∀ j : ℕ, j < r ∨ j = 0 → whCut ψ (parInd b σ) j = splitDoublingNBlock b j * leviWh ψ b σ := by
  first | exact @GlobalTheory.FinGL.WhCutInd.degenerateWhittakerDim_parabolicInduction | exact GlobalTheory.FinGL.WhCutInd.degenerateWhittakerDim_parabolicInduction | (intros; apply GlobalTheory.FinGL.WhCutInd.degenerateWhittakerDim_parabolicInduction <;> assumption)
end _root_.GlobalTheory.T
