-- Prove2me | solution 1 for Formalism.MainNotions.BlochKatoDuality.second_proposition_every_localisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:10:06.737786+00:00
-- url     : https://prove2.me/submissions/6eda61c2-a8be-4ac8-9b2b-552c94e9580b

import Definitions.hex_eb.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoDuality
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Theorems.hex_c3.hex_78.Thm_Formalism_MainNotions_BlochKatoDuality_Br_length_bound_over_period
import Theorems.hex_8d.hex_fb.Thm_Formalism_MainNotions_BlochKatoDuality_low_degree_admissible_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
open Formalism Formalism.MainNotions Formalism.MainNotions.BlochKatoDuality
namespace Formalism.MainNotions.BlochKatoDuality
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h1 : adm1 D) (h2 : adm2 D) (h3 : adm3 D) (h5 : adm5 D)
    (h6 : adm6 D) : Conclusion2 D :=
  fun l _ K => Br.length_bound_over_period _ (h1 l K) (h2 l K) (h3 l K) (low_degree_admissible_holds D l K) (h5 l K) (h6 l K)
end Formalism.MainNotions.BlochKatoDuality
