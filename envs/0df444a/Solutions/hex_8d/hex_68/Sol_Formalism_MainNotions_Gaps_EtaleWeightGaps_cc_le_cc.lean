-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.cc_le_cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:30:13.77905+00:00
-- url     : https://prove2.me/submissions/2c557d56-437f-4bb0-b342-3852979b715c

import Definitions.hex_e3.hex_d3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LenAtEqZeroOfSubsingleton
import Definitions.hex_a8.hex_ac.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_VEtNonnegOfTied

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
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution {large₂ : SizeData₂ D} {K : KAdm} {H : KHyp} {C2 A2 CR Ch Ah Cq Aq Gc PH Prw Pet Pd : ℝ} {ka : WeightFamilies.Wt D j}
    (hP : PolyDom (j := j) D B large₂ K H C2 A2 CR Ch Ah Cq Aq Gc PH Prw Pet Pd ka) (wL : WeightFamilies.Wt D j) :
    cc D large₂ H.Cc H.Ac H.CRc wL ≤ cc D large₂ C2 A2 CR wL := by
  unfold cc
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hP.2.2.2.2.2.2.1 (sq_nonneg _)) (Nat.cast_nonneg _)
end Formalism.MainNotions.Gaps.EtaleWeightGaps
