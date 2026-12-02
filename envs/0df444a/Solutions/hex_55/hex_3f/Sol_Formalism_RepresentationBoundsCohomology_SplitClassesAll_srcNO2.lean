-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.SplitClassesAll.srcNO2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:06:39.168705+00:00
-- url     : https://prove2.me/submissions/348aef3c-b69a-465f-9c1c-0b136af688e2

import Definitions.hex_29.hex_33.Def_Formalism_WachLatticeTwists_SplitClassesAll_SourceTwoCasesOrSubfield
import Definitions.hex_7c.hex_69.Def_Formalism_WachLatticeTwists_SplitClassesAll_SplitClassesProofs_SrcNO
import Definitions.hex_57.hex_da.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_LiftCaseAHerrSources
import Definitions.hex_af.hex_c9.Def_Formalism_WachLatticeTwists_SplitClassesAll_SplitClassesProofs_SourceCaseBSpecialHolds
import Theorems.hex_28.hex_52.Thm_Formalism_RepresentationBoundsCohomology_SplitClassesAll_source_two_cases_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SplitClassesAll
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2 Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JN
namespace Formalism.RepresentationBoundsCohomology.SplitClassesAll
theorem _root_.solution : StatSrcNO2 := by
  intro ℓ _ O _ _ H₁ H₂ _ _ _ _ _ _ _ _ Hf₁ Hf₂ g e' hS
  obtain ⟨e, he, h⟩ := hS
  exact ⟨e, he, source_two_cases_holds ℓ H₁ H₂ _ _ _ e h⟩
end Formalism.RepresentationBoundsCohomology.SplitClassesAll
