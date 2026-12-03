-- Prove2me | solution 1 for Formalism.MainNotions.N.K.lv_smulA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:36:39.470153+00:00
-- url     : https://prove2.me/submissions/7fc21403-5060-4825-9dd3-599d8290fc74

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Finset Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.SF
variable (O : Type) [CommRing O] {A : Type} [Ring A] [Algebra O A] (x : A)
namespace Formalism.MainNotions.N.K
theorem _root_.solution (a : A) (p : LeftId O x) : lv O x (a • p) = a * lv O x p := rfl
end Formalism.MainNotions.N.K
