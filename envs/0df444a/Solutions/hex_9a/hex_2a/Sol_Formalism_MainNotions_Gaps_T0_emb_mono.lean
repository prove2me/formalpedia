-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.T0.emb_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:18:46.045262+00:00
-- url     : https://prove2.me/submissions/22d6ef04-1e1e-49c2-a2ee-3dde9cd52ba1

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_dd.hex_aa.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ThetaLeMsupOfSetC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.T0
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace Formalism.MainNotions.Gaps.T0
theorem _root_.solution (X : PJ D B P j) (w : WeightFamilies.Wt D j) {N N' : Submodule (𝓞 B.KO) (B.Cusp j w)} (h : N ≤ N') :
    X.emb w N ≤ X.emb w N' :=
  Submodule.map_mono h
end Formalism.MainNotions.Gaps.T0
