-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln17.ro_le_arc_len
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:33:09.996227+00:00
-- url     : https://prove2.me/submissions/f4bca66b-97e8-4817-83a2-185a432c377a

import Mathlib
import Definitions.hex_33.hex_64.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGaloisExtendingAlgHom
import Definitions.hex_f3.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLenLeOneOfNoThick
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17
namespace Formalism.MainNotions.N.Ln17
theorem _root_.solution : ∀ {n : ℕ} (A : Formalism.MainNotions.ArcLiftingSetup.ArcP n) (c : ZMod n),
    Formalism.MainNotions.LocalTheoryWindows.ro A.ty A.len c ≤ A.len c := by
  intro n A c
  unfold Formalism.MainNotions.LocalTheoryWindows.ro Formalism.MainNotions.LocalTheoryWindows.thickLv
  exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le
end Formalism.MainNotions.N.Ln17
