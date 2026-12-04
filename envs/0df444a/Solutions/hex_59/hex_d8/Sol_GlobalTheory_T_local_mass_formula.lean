-- Prove2me | solution 1 for GlobalTheory.T.local_mass_formula
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:52:27.626277+00:00
-- url     : https://prove2.me/submissions/8d02ea2b-2120-405a-b91d-bc2562875c32

import Mathlib
import Definitions.hex_73.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalMassFormula
import Definitions.hex_1a.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BinaryMassMeans_MeanVal
import Definitions.hex_77.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalMassFormulaStatement
import Theorems.hex_53.hex_ee.Thm_GlobalTheory_CompanionTheory_SW_LocBin_locMass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Mass
set_option maxHeartbeats 1000000
theorem solution : LocMass := by
  first | exact @GlobalTheory.CompanionTheory.SW.LocBin.locMass | (intros; apply GlobalTheory.CompanionTheory.SW.LocBin.locMass <;> all_goals assumption)
