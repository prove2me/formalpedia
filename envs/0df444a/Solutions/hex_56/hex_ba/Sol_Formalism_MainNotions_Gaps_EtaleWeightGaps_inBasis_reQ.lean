-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.inBasis_reQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:14:13.725157+00:00
-- url     : https://prove2.me/submissions/fe2de7f0-bb45-492a-89f9-ebeaed5f789d

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_98.hex_c1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsGlobalFamilyQuotientBounded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j} (G0 : GlobalFamilyData X ka wL wF) (rq : ℕ) (th : Fin rq → B.Mlat j ka)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (la : HeightOneSpectrum (𝓞 B.KO)) :
    InBasis ({ G0 with rq := rq, th := th } : GlobalFamilyData X ka wL wF) la ↔ InBasis G0 la := Iff.rfl
end Formalism.MainNotions.Gaps.EtaleWeightGaps
