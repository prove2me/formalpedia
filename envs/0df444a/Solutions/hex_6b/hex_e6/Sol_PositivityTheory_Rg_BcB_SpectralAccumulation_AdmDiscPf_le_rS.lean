-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.AdmDiscPf.le_rS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:52:41.620193+00:00
-- url     : https://prove2.me/submissions/6eb9534e-34e7-4a78-a114-95ec409c7ec2

import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_31.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PPrAdm
import Definitions.hex_8e.hex_d4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_ContinuousAdmissibleReps_AdmissibleDiscreteSpaces
import Theorems.hex_ed.hex_d6.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_hw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.LevelTypeProj PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.AdmDiscPf
variable {E : Type} [Field E] {n : ℕ}
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.AdmDiscPf
theorem _root_.solution (X : Submodule ℂ (Kinf E n → ℂ)) : X ≤ rS X := fun w hw =>
  Submodule.subset_span ⟨w, hw, 1, funext fun x => by rw [mul_one]⟩
end PositivityTheory.Rg.BcB.SpectralAccumulation.AdmDiscPf
