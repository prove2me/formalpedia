-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.tiedEt_reQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:25:36.618188+00:00
-- url     : https://prove2.me/submissions/96fee79b-de2e-4ca6-9304-fba70edc9226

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
theorem _root_.solution (large₂ : SizeData₂ D) (Cf Af : ℝ) :
    ({ G0 with rq := rq, th := th } : GlobalFamilyData X ka wL wF).TiedEt large₂ Cf Af ↔ G0.TiedEt large₂ Cf Af := Iff.rfl
end Formalism.MainNotions.Gaps.EtaleWeightGaps
