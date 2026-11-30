-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.theorem_zero_of_local_and_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:25:33.901622+00:00
-- url     : https://prove2.me/submissions/d7791ac7-bc6d-4da9-b03a-265bddb99f69

import Definitions.hex_e3.hex_d3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LenAtEqZeroOfSubsingleton
import Definitions.hex_dd.hex_cc.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfLocalAndSum
import Theorems.hex_22.hex_7c.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_concl_of_nat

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
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (hL : LocalBoundHypothesis D B P) (hS : SumBoundHypothesis D B P) : Conclusion1Of2 (D := D) (B := B) (P := P) := by
  unfold Conclusion1Of2
  intro large₂ X K H Ch Ah Cq Aq C2 A2 CR CT hA hB hEx j h1 h2 S ka wL wF T nP nW h0 nus hH
  obtain ⟨G, Gc, PH, Prw, Pet, Pd, hT, hD, hSh, hP, Qf, hOk, hHt⟩ := hEx j h1 h2 S ka wL wF T nP nW h0 nus hH
  have hsum := hS large₂ X K H Ch Ah Cq Aq C2 A2 CR CT hA hB j h1 h2 S ka wL wF T nP nW h0 nus hH G Gc PH Prw Pet Pd
    hT hD hSh hP Qf hOk hHt
  have hloc := hL large₂ X K H Ch Ah Cq Aq C2 A2 CR CT hA hB j h1 h2 S ka wL wF T nP nW h0 nus hH G Gc PH Prw Pet Pd
    hT hD hSh hP
  exact concl_of_nat (X j h1 h2) S ka wL wF T nus _ (fun la => rLa (Qf la) K.CRm T (cc D large₂ C2 A2 CR wL))
    hH.2.2.2.1.1 hsum.1 hsum.2.1 hsum.2.2
    (fun la e he V' hV' => hloc la (Qf la) (hOk la) (hHt.1 la) e he V' hV')
end Formalism.MainNotions.Gaps.EtaleWeightGaps
