-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairBridge.actUU
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:28:10.017945+00:00
-- url     : https://prove2.me/submissions/a6cf24b7-db87-4a10-b86a-681a2f48b8e7

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_ec.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairMultiplicityGenericUnitaryStatement
import Definitions.hex_8c.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairMultiplicityTopCycleStatement
import Definitions.hex_a9.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActionUnipotentRadicalReal
import Theorems.hex_68.hex_66.Thm_GlobalTheory_CompanionTheory_PairBridge_actUU_of
import Theorems.hex_69.hex_9a.Thm_GlobalTheory_T_pair_multiplicity_generic_unitary
import Theorems.hex_79.hex_83.Thm_GlobalTheory_T_pair_multiplicity_top_cycle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairBridge
open CompanionTheory.D.LK (Pos key)
open PositivityTheory.RgBcC.RealD (annL creL liftL xL bdL adLL adCL evLc evLv evKP kA pA inUU omU SuppL DegL IsPairA)
open GlobalTheory.CompanionTheory.PairMult (annq creq liftq Tl Ts bdq adLq lFq c1 c2 ev2 evB SuppQ DegQ inUL inKU omQ topq PairRel IsSubL)
variable {n : ℕ}
theorem solution : PositivityTheory.RgBcC.RealD.ActUU := by
  exact actUU_of GlobalTheory.T.pair_multiplicity_generic_unitary GlobalTheory.T.pair_multiplicity_top_cycle
