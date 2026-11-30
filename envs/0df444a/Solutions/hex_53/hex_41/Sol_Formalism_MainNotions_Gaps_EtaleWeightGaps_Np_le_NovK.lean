-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Np_le_NovK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:08:58.789812+00:00
-- url     : https://prove2.me/submissions/868b9ee9-8362-4c47-8d39-f51b2c5d1027

import Definitions.hex_f4.hex_53.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ReductionUniformizerSmulMem
import Definitions.hex_a1.hex_e8.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_GeneratorsLeRestrictedSpan
import Theorems.hex_30.hex_9e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_generators_le_restricted_span
import Theorems.hex_71.hex_37.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ZK_le_NovK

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
variable {X : PJ D B P j} {wL wF : WeightFamilies.Wt D j} {T : ℕ} (G : GlobalFamilyData X (addL wF wL T) wL wF)
  (la : HeightOneSpectrum (𝓞 B.KO))
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (e : ℕ) : Np G la e ≤ (NovK G la).restrictScalars (Op X la G.N) :=
  sup_le (sup_le inf_le_right (generators_le_restricted_span G la)) (fun _ hx => ZK_le_NovK G la hx.2)
end Formalism.MainNotions.Gaps.EtaleWeightGaps
