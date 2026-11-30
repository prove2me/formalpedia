-- Prove2me | solution 1 for Formalism.MainNotions.BlochKatoDuality.ramification_two_and_conjugation_at_q_and_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:00:25.105127+00:00
-- url     : https://prove2.me/submissions/77905cd8-2720-40a8-b3b7-e569f3b1b47a

import Definitions.hex_eb.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoDuality
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Theorems.hex_0f.hex_bb.Thm_Formalism_MainNotions_BlochKatoDuality_Br_absorption_over_period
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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h1 : adm1 D) (h2 : adm2 D) (h6 : adm6 D) : Conclusion1 D :=
  fun l _ K => Br.absorption_over_period _ (h1 l K) (h2 l K) (low_degree_admissible_holds D l K) (h6 l K)
end Formalism.MainNotions.BlochKatoDuality
