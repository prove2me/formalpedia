-- Prove2me | solution 1 for Formalism.L2.recQPl_sub_badPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:38:45.760298+00:00
-- url     : https://prove2.me/submissions/48d33a0c-57ee-42ae-933b-bf7f57c7ca9d

import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_18.hex_a5.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsLevel
import Definitions.hex_9d.hex_57.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open Formalism Formalism.L2
namespace Formalism.L2
theorem _root_.solution (D : D7) (i : D.nd.Loc) : recQPl D i ⊆ badPl D i := by
  rintro v ⟨w, hw, h | h⟩
  · exact ⟨w, hw, Or.inl h⟩
  · exact ⟨w, hw, Or.inr (Or.inr h)⟩
end Formalism.L2
