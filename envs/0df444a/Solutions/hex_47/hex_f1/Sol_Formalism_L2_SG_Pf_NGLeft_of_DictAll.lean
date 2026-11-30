-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NGLeft_of_DictAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:29:36.609159+00:00
-- url     : https://prove2.me/submissions/a488973e-25a4-4bb2-bb9f-3b5f158c805e

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Definitions.hex_64.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGDictPf
import Theorems.hex_94.hex_c8.Thm_Formalism_L2_SG_Pf_glue_constants_holds
import Theorems.hex_9f.hex_33.Thm_Formalism_L2_SG_NGDict_NGLeft_of_dict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.MainNotions.BridgeLemma Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.NGDict
namespace Formalism.L2.SG.Pf
theorem _root_.solution (k r : ℕ) (hk : 4 * r + 7 ≤ k) (hD : DictAll k r) : NGLeft k r 22 7 :=
  NGLeft_of_dict k r hk (glue_constants_holds k r) hD
end Formalism.L2.SG.Pf
