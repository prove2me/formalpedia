-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.inCurve_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:54:35.702478+00:00
-- url     : https://prove2.me/submissions/77659064-ea98-4bf6-9dd9-c749a32b9e22

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
import Theorems.hex_1d.hex_37.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_osK_sub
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
variable {G}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
theorem _root_.solution (Q : LocalPointData G la) (h : Jid X la G.w = ⊤) : Q.InCurve := by
  have := osK_sub h
  have := subsingleton_quotient_of_ideal_eq_top h wF
  refine ⟨?_, ⟨fun x _ => Subsingleton.elim x 0⟩, ?_⟩
  · refine ⟨?_⟩
    rw [show (⊤ : Submodule (Kp X la G.N) (OsK X la G.w)) = ⊥ from Subsingleton.elim _ _]
    exact Submodule.fg_bot
  · exact ⟨fun a b _ => Subsingleton.elim a b, fun v => ⟨0, Subsingleton.elim _ _⟩⟩
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
