-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.subsingleton_quotient_of_ideal_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:50:11.512341+00:00
-- url     : https://prove2.me/submissions/3240f202-fe8f-47ae-bf96-d9f3ee020262

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
import Theorems.hex_b1.hex_92.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_quot_top_sub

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
variable {la : HeightOneSpectrum (𝓞 B.KO)} {N : ℕ} {w : Fin N → B.Cusp j wL}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
theorem _root_.solution (h : Jid X la w = ⊤) (u : WeightFamilies.Wt D j) : Subsingleton (SectionSheafQuotient X la w u) := by
  unfold SectionSheafQuotient
  rw [h, Submodule.top_smul]
  exact quot_top_sub
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
