-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.allLeaves_and
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:39:53.058339+00:00
-- url     : https://prove2.me/submissions/3a49ac01-7856-4a3c-ba81-3e3ef6bbb37b

import Definitions.hex_f6.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_SplitInv
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_82.hex_3b.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PChordA
import Definitions.hex_bb.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PExpTw
import Definitions.hex_76.hex_71.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_InfInd2Holds
import Definitions.hex_4d.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_SeparationOfSixInputs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Cz
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E]
    {P Q : ∀ M : ℕ, Submodule ℂ (Sm E M) → Prop} : ∀ {N : ℕ} (t : Tr E N), t.AllLeaves P → t.AllLeaves Q →
      t.AllLeaves (fun M V => P M V ∧ Q M V)
  | _, .leaf _ _, hp, hq => ⟨hp, hq⟩
  | _, .node t₁ t₂, hp, hq => ⟨solution t₁ hp.1 hq.1, solution t₂ hp.2 hq.2⟩
end PositivityTheory.Rg.BcB.SpectralAccumulation.Cz
