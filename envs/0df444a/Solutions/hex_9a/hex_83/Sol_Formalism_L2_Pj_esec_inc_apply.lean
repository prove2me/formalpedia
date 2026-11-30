-- Prove2me | solution 1 for Formalism.L2.Pj.esec_inc_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:54:47.069154+00:00
-- url     : https://prove2.me/submissions/3df233ba-d139-4850-a337-0497e784a40c

import Definitions.hex_cb.hex_7a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveOpen
import Definitions.hex_47.hex_ab.Def_Formalism_LocalToGlobal_ProjectiveLattices_ESecPfA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {D : D7} {T : Top D} (h : LawsP T) {j : ℕ} (hj : InR D j)
include h hj
namespace Formalism.L2.Pj
theorem _root_.solution {w : WeightFamilies.Wt D j} (F : (recB h.toLawsCore).Cusp j w) :
    (recPJ h j hj).inc w F = AddMonoidAlgebra.single (deg w) (F : T.R j) := rfl
end Formalism.L2.Pj
