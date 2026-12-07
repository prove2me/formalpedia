-- Prove2me | solution 2 for GlobalTheory.T.casimir_unitaryGroup_acts_by_scalar_smoothVectors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:12:02.392897+00:00
-- url     : https://prove2.me/submissions/881792b7-ec06-443c-8000-aa8dbf2e7cd9

import Mathlib
import Definitions.hex_28.hex_04.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CasimirUnitaryGroupActsByScalarSmoothVectors
import Mathlib
import Definitions.hex_2d.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InvSqrtTwo
import Definitions.hex_d9.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CasimirUnitaryGroupActsByScalarSmoothVectorsStatement
import Theorems.hex_6f.hex_de.Thm_GlobalTheory_TypeSum_CasBasis_casimir_scalar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Mx n → (H →L[ℂ] H)), Std ε σ → ∃ χ : ℂ, ∀ v, Sm ε σ v → ∑ b, dRep σ (pB ε b) (dRep σ (pB ε b) v) = χ • v + ∑ i, dRep σ (kB ε i) (dRep σ (kB ε i) v) := by
  first | exact @GlobalTheory.TypeSum.CasBasis.casimir_scalar | exact GlobalTheory.TypeSum.CasBasis.casimir_scalar | (intros; apply GlobalTheory.TypeSum.CasBasis.casimir_scalar <;> assumption)
end _root_.GlobalTheory.T
