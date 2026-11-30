-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.hypC_of_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:51:49.203467+00:00
-- url     : https://prove2.me/submissions/3fe1c741-c720-4ed2-ae73-c6a2a326706f

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_dd.hex_cc.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfLocalAndSum
import Definitions.hex_a8.hex_ac.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_VEtNonnegOfTied
import Definitions.hex_3a.hex_63.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IsLatticeOfAdmissible
import Definitions.hex_53.hex_40.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ModulusPosOfThirdHypothesis
import Definitions.hex_b0.hex_cc.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroSplitOfLocalAndSum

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
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
variable {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution {large₂ : SizeData₂ D} {H : KHyp} {C2 A2 CR Bx CT : ℝ} {S : Scal B} {T nP nW : ℕ} {h0 : ℝ}
    {nus : HeightOneSpectrum (𝓞 B.KO) → ℝ} (h : Hyp large₂ X H C2 A2 CR Bx CT S ka wL wF T nP nW h0 nus) :
    HypC large₂ X H C2 A2 CR Bx CT S ka wL wF T nP nW h0 nus := by
  obtain ⟨a1, a2, a3, ⟨b1, b2, b3, -⟩, a5, a6, a7, a8⟩ := h
  exact ⟨a1, a2, a3, ⟨b1, b2, b3⟩, a5, a6, a7, a8⟩
end Formalism.MainNotions.Gaps.EtaleWeightGaps
