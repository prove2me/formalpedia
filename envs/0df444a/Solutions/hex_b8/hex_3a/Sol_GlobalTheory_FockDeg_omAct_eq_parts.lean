-- Prove2me | solution 1 for GlobalTheory.FockDeg.omAct_eq_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:42:51.613159+00:00
-- url     : https://prove2.me/submissions/78cfec5c-7d0c-4d44-8f9d-af457ebb9db5

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
import Theorems.hex_ea.hex_15.Thm_GlobalTheory_FockDeg_omAct_eq_up_add_down
import Theorems.hex_fa.hex_58.Thm_GlobalTheory_FockDeg_plusPart_omAct
import Theorems.hex_58.hex_13.Thm_GlobalTheory_FockDeg_minusPart_omAct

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
theorem _root_.solution {M : Matrix (Ln p q r s) (Ln p q r s) ℂ}
    (hM : ∀ l l', linePos l = linePos l' → M l l' = 0) (P : Pol p q r s) :
    omAct p q r s M P = plusPart (omAct p q r s M) P + minusPart (omAct p q r s M) P := by
  rw [plusPart_omAct hM, minusPart_omAct hM, omAct_eq_up_add_down hM, LinearMap.add_apply]
end GlobalTheory.FockDeg
