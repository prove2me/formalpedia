-- Prove2me | solution 1 for GlobalTheory.T.archimedean_cutoff_continuous_compact_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:28:48.601278+00:00
-- url     : https://prove2.me/submissions/71ff37e5-357a-422d-95cd-bf3f3a2c9ed4

import Mathlib
import Definitions.hex_e3.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanCutoffContinuousCompactSupport
import Definitions.hex_eb.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThPr
import Definitions.hex_e0.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureAdelicFunctionFormulaStatement
import Definitions.hex_4c.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundedDenominatorsCompactIdeleSetStatement
import Definitions.hex_19.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanCutoffContinuousCompactSupportStatement
import Theorems.hex_0e.hex_32.Thm_GlobalTheory_CompanionTheory_BasePsi_phiA_test


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter GroundTheory.Global PositivityTheory.Rg.Base1 GlobalTheory.CompanionTheory.BasePsi
open scoped ENNReal NNReal Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (G : Ainf F → ℝ) (a : (AF F)ˣ), Continuous G → HasCompactSupport G →
    Continuous (phiA G a) ∧ HasCompactSupport (phiA G a) := by
  first | exact @GlobalTheory.CompanionTheory.BasePsi.phiA_test | exact GlobalTheory.CompanionTheory.BasePsi.phiA_test | (intros; apply GlobalTheory.CompanionTheory.BasePsi.phiA_test <;> assumption)
end _root_.GlobalTheory.T
