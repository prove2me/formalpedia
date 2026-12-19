-- Prove2me | solution 1 for UpperTheory.N.starS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T08:25:29.703394+00:00
-- url     : https://prove2.me/submissions/9852e647-dad3-457f-8e2f-965f9d18bb5b

import Definitions.hex_85.hex_7a.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowAtOfSetup
import Definitions.hex_af.hex_b8.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowGlue
import Definitions.hex_26.hex_76.Def_Development_AutomorphicArithmetic_ResidueCharacters_StarS
import Theorems.hex_ed.hex_b9.Thm_UpperTheory_N_rowC
import Theorems.hex_49.hex_8e.Thm_UpperTheory_N_starSF_of_rowC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
namespace UpperTheory.N
theorem _root_.solution (hP : Hypotheses₂) : UpperTheory.N.StarSF := by
  obtain ⟨A, B, hA, hB, h⟩ := UpperTheory.N.rowC hP
  exact UpperTheory.N.starSF_of_rowC A B hA hB h
end UpperTheory.N
