-- Prove2me | solution 1 for GlobalTheory.T.dividedPowerRowOperator_mem_dualWeylEndSubalgebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:22:44.554353+00:00
-- url     : https://prove2.me/submissions/fd558381-a34d-45eb-a6a4-4c67d5bfeb2e

import Mathlib
import Definitions.hex_16.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerRowOperatorMemDualWeylEndSubalgebra
import Mathlib
import Definitions.hex_57.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubst
import Definitions.hex_82.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerRowOperatorMemDualWeylEndSubalgebraStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_c6.hex_3b.Thm_GlobalTheory_GenCoef_rowDiv_mem_dwAlg
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.GenCoef
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] (N : ℕ) (ν : Fin N → ℕ) (a b : Fin N), a ≠ b → ∀ k : ℕ, ∃ p ∈ dwAlg O N ν, ∀ f : dualWeyl O N N ν, (p f : MvPolynomial (Fin N × Fin N) O) = rowDiv O a b k (f : MvPolynomial (Fin N × Fin N) O) := by
  first | exact @GlobalTheory.GenCoef.rowDiv_mem_dwAlg | exact GlobalTheory.GenCoef.rowDiv_mem_dwAlg | (intros; apply GlobalTheory.GenCoef.rowDiv_mem_dwAlg <;> assumption)
end _root_.GlobalTheory.T
