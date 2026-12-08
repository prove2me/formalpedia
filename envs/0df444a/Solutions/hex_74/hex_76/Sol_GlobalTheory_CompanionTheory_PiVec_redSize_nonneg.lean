-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PiVec.redSize_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T03:58:01.164485+00:00
-- url     : https://prove2.me/submissions/bc091c28-dc85-4f3b-8250-1f87a592360e

import Mathlib
import Definitions.hex_fb.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleCoordinatesBoundedRise
import Definitions.hex_9e.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RedSizeRatGLMul
import Theorems.hex_01.hex_fc.Thm_GlobalTheory_CompanionTheory_PiVec_logSize_nonneg_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E1 PositivityTheory.Rg.BcB.Desc
open GroundTheory.Automorphic.Reduction (adelicBorel maxCompact posIdele diagUnits)
open scoped ENNReal
attribute [local instance] borelH
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PiVec
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.PiVec
theorem _root_.solution {n : ℕ} (g : GA E n) : 0 ≤ redSize g :=
  le_ciInf fun _ => logSize_nonneg_cm _
end GlobalTheory.CompanionTheory.PiVec
