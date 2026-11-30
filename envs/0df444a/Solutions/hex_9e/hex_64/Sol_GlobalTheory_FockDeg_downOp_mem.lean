-- Prove2me | solution 1 for GlobalTheory.FockDeg.downOp_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T10:10:07.672034+00:00
-- url     : https://prove2.me/submissions/6b56f1ab-fb61-4fa3-80a7-4c0111932588

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
import Theorems.hex_8e.hex_d5.Thm_GlobalTheory_FockDeg_downOp_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockDeg
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial Matrix
variable {p q r s : ℕ}
namespace GlobalTheory.FockDeg
theorem _root_.solution (M : Matrix (Ln p q r s) (Ln p q r s) ℂ) (d : ℕ) (P : Pol p q r s)
    (hP : P ∈ homog (Ix p q × Ix r s) d) : downOp M P ∈ homog (Ix p q × Ix r s) (d - 2) := by
  rw [downOp_apply]
  refine Submodule.sum_mem _ fun l _ => Submodule.sum_mem _ fun l' _ => Submodule.smul_mem _ _ ?_
  exact (IsHomogeneous.pderiv (i := l') hP).pderiv (i := l)
end GlobalTheory.FockDeg
