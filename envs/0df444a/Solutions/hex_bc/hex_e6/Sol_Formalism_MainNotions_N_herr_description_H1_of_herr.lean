-- Prove2me | solution 1 for Formalism.MainNotions.N.herr_description_H1_of_herr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:16:09.390988+00:00
-- url     : https://prove2.me/submissions/d2529d5c-7b0a-44d9-98e2-8e508dd9e1ed

import Definitions.hex_a3.hex_22.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_WachRestrictionOfLiftingPackage
import Definitions.hex_0e.hex_9f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ClassMapInjectiveBijectiveNorms
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_ed.hex_3b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_HerrDescriptionH1OfHerr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions
namespace Formalism.MainNotions.N
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (h : Formalism.MainNotions.LocalSituation.ClassMapInjectiveBijectiveNorms D HW F) : Formalism.MainNotions.DeltaInvariantLattices.adm2 D HW F := by
  intro l _ K s LL hg T _ _
  refine ⟨(h l K s LL hg).2.1 T, fun _ hp => ?_⟩
  have hA := (h l K s LL hg).1 (fun e => absurd e hp) T
  exact ⟨hA.1, fun w => hA.2.1 w⟩
end Formalism.MainNotions.N
