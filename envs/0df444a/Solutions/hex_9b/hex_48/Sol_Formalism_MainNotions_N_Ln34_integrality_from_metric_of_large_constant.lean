-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.integrality_from_metric_of_large_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:32:08.325533+00:00
-- url     : https://prove2.me/submissions/0168d937-c00b-4f0b-9fa9-23470e5ad88b

import Definitions.hex_a3.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_MainPf
import Definitions.hex_72.hex_39.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U1linkPf
import Definitions.hex_58.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_MainFinal
import Theorems.hex_2e.hex_5c.Thm_Formalism_MainNotions_N_Ln34_lifting_theorem_of_uniform_link
import Theorems.hex_f5.hex_41.Thm_Formalism_MainNotions_N_Ln34_u1link_pf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution :
    ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
      (CA CB CK C : ℝ), 160 ≤ C → FontExAll D HW F → DdRFull D → DiRank D HW F Cm →
        IntegralityFromMetric D HW F Cm CA CB CK C :=
  lifting_theorem_of_uniform_link u1link_pf
end Formalism.MainNotions.N.Ln34
