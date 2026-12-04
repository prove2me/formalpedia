-- Prove2me | solution 2 for GlobalTheory.T.local_mass_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:31:28.11165+00:00
-- url     : https://prove2.me/submissions/2d3c29c2-3d79-45e1-a13a-3ecf88aa1088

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
namespace _root_.GlobalTheory.T
theorem _root_.solution : LocMass := by
  first | exact @GlobalTheory.CompanionTheory.SW.LocBin.locMass | exact GlobalTheory.CompanionTheory.SW.LocBin.locMass | (intros; apply GlobalTheory.CompanionTheory.SW.LocBin.locMass <;> assumption)
end _root_.GlobalTheory.T
