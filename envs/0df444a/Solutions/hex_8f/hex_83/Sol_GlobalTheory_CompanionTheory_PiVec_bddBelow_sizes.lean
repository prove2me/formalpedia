-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PiVec.bddBelow_sizes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T03:57:58.189975+00:00
-- url     : https://prove2.me/submissions/7330c4fb-6a29-42a1-b948-841f81ab73ee

import Mathlib
import Definitions.hex_fb.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleCoordinatesBoundedRise
import Definitions.hex_9e.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RedSizeRatGLMul
import Theorems.hex_01.hex_fc.Thm_GlobalTheory_CompanionTheory_PiVec_logSize_nonneg_cm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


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
theorem _root_.solution {n : ℕ} (g : GA E n) :
    BddBelow (Set.range fun γ : GL (Fin n) E => logSize (ratGL E n γ * g)) :=
  ⟨0, by rintro _ ⟨γ, rfl⟩; exact logSize_nonneg_cm _⟩
end GlobalTheory.CompanionTheory.PiVec
