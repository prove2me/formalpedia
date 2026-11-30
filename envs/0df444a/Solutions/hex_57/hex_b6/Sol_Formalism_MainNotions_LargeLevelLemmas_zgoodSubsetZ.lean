-- Prove2me | solution 1 for Formalism.MainNotions.LargeLevelLemmas.zgoodSubsetZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:32:44.365448+00:00
-- url     : https://prove2.me/submissions/1dd365cf-9190-45c1-8fbb-2fa726a07966

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.LargeLevelLemmas
open Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {D : D7}
namespace Formalism.MainNotions.LargeLevelLemmas
theorem _root_.solution (i : D.nd.Loc) : D.nd.Zgood i ⊆ D.nd.Z i := by
  intro x hx
  rw [D.Z_tie]
  rw [D.Zgood_tie] at hx
  exact hx.1
end Formalism.MainNotions.LargeLevelLemmas
