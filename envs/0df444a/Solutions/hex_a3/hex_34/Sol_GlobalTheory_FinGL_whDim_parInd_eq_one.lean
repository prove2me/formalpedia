-- Prove2me | solution 1 for GlobalTheory.FinGL.whDim_parInd_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:31:56.267133+00:00
-- url     : https://prove2.me/submissions/089307ef-c1e9-4db0-aa55-580bb5d7c9c8

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_89.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviWhittakerEqOneOfCuspidalStatement
import Definitions.hex_35.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerateWhittakerDimParabolicInductionCuspidalStatement
import Definitions.hex_5a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimParabolicInductionCuspidalEqOne
import Theorems.hex_6e.hex_35.Thm_GlobalTheory_FinGL_degenerateWhittakerDim_zero_eq_whittakerDim
import Theorems.hex_0c.hex_ab.Thm_GlobalTheory_FinGL_numBlockSetsOfTotalSize_zero_eq_one
import Theorems.hex_9c.hex_a5.Thm_GlobalTheory_T_degenerateWhittakerDim_parabolicInduction_cuspidal
import Theorems.hex_7c.hex_1e.Thm_GlobalTheory_T_levi_whittaker_eq_one_of_cuspidal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FinGL Formalism.L2.DIV Module
open GlobalTheory GlobalTheory.FinGL
namespace GlobalTheory.FinGL
theorem _root_.solution : ∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ), ψ ≠ 1 → ∀ (r : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (b : Fin r → ℕ) (σ : Representation ℂ (blockTri (κ := F) b) V), IsCuspDatum b σ → whDim ψ (parInd b σ) = 1 := by
  intro F _ _ ψ hψ r V _ _ _ b σ hσ
  rw [← degenerateWhittakerDim_zero_eq_whittakerDim, GlobalTheory.T.degenerateWhittakerDim_parabolicInduction_cuspidal F ψ hψ r V b σ hσ 0 (Or.inr rfl), numBlockSetsOfTotalSize_zero_eq_one,
    GlobalTheory.T.levi_whittaker_eq_one_of_cuspidal F ψ hψ r V b σ hσ]
end GlobalTheory.FinGL
