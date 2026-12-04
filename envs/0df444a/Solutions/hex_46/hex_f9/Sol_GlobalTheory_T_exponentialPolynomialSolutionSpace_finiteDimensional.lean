-- Prove2me | solution 1 for GlobalTheory.T.exponentialPolynomialSolutionSpace_finiteDimensional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:29:16.839481+00:00
-- url     : https://prove2.me/submissions/2e7c30e3-499b-41ee-97d0-de7388bf9602

import Mathlib
import Definitions.hex_5d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialPolynomialSolutionSpaceFiniteDimensio
import Definitions.hex_55.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemExpSolCons
import Definitions.hex_8b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialPolynomialSolutionSpaceFiniteDimensioStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_a0.hex_8d.Thm_GlobalTheory_HCF_expSol_finiteDimensional


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ l : List ℂ, FiniteDimensional ℂ (expSol l) := by
  first | exact @GlobalTheory.HCF.expSol_finiteDimensional | exact GlobalTheory.HCF.expSol_finiteDimensional | (intros; apply GlobalTheory.HCF.expSol_finiteDimensional <;> assumption)
end _root_.GlobalTheory.T
