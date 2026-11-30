-- Prove2me | solution 1 for GlobalTheory.FockAlg.HarmLift.minusPart_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:22:49.336392+00:00
-- url     : https://prove2.me/submissions/063b2331-01e5-4ab9-878b-0be12a334ae7

import Mathlib
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerDecompositionFockNoncompactParts
import Definitions.hex_7b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLineMatrixKroneckerRightFactor
import Definitions.hex_d4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStable
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFockHarmonicRepresentative
import Theorems.hex_9e.hex_64.Thm_GlobalTheory_FockDeg_downOp_mem
import Theorems.hex_7b.hex_65.Thm_GlobalTheory_FockDeg_fockAct1_eq
import Theorems.hex_d2.hex_e3.Thm_GlobalTheory_FockDeg_lineMatrixKroneckerLeftFactor_eq_zero_of_isPC
import Theorems.hex_58.hex_13.Thm_GlobalTheory_FockDeg_minusPart_omAct
import Theorems.hex_42.hex_3e.Thm_GlobalTheory_JointHarm_fockAct1_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.FockAlg MvPolynomial GlobalTheory.FockDeg
open GlobalTheory GlobalTheory.FockAlg GlobalTheory.FockAlg.HarmLift
variable {p q r s : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.FockAlg.HarmLift
theorem _root_.solution {Z : Mat p q} (hZ : IsPC Z) {d : ℕ} {Q : Pol p q r s}
    (hQ : Q ∈ homog (Ix p q × Ix r s) d) :
    minusPart (fockAct1 p q r s Z) Q ∈ homog (Ix p q × Ix r s) (d - 2) := by
  rw [fockAct1_eq, minusPart_omAct (lineMatrixKroneckerLeftFactor_eq_zero_of_isPC hZ)]
  exact downOp_mem _ d Q hQ
end GlobalTheory.FockAlg.HarmLift
