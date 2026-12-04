-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.inBasis_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:04:41.056958+00:00
-- url     : https://prove2.me/submissions/3b6edca5-489d-4fe2-8ef9-702d465408c6

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
import Theorems.hex_4b.hex_ff.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_subsingleton_quotient_of_ideal_eq_top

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
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
variable {la : HeightOneSpectrum (𝓞 B.KO)} (G : GlobalFamilyData X ka wL wF)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
theorem _root_.solution (h : Jid X la G.w = ⊤) (hdel : G.del = 0) : InBasis G la := by
  have : IsEmpty (Fin G.del) := by rw [hdel]; infer_instance
  have := subsingleton_quotient_of_ideal_eq_top h wF
  refine ⟨linearIndependent_empty_type, ?_⟩
  refine Submodule.eq_top_iff'.2 fun x => ?_
  rw [Subsingleton.elim x 0]; exact zero_mem _
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
