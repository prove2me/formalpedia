-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.lenQ_tsum_of_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:38:28.761665+00:00
-- url     : https://prove2.me/submissions/4cf62643-8a64-4a43-87a6-d03bf1da6d4d

import Definitions.hex_6f.hex_d1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PublishedIntClosHolds
import Definitions.hex_6c.hex_b0.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocalFormOfWeakForm
import Definitions.hex_e3.hex_d3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LenAtEqZeroOfSubsingleton
import Theorems.hex_9d.hex_1e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_lenQ_of_ge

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
theorem _root_.solution {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j} (G : GlobalFamilyData X ka wL wF) (hj : D.R.m ≤ j)
    (CRm : ℝ) (T : ℕ) (c : ℝ) :
    Summable (fun la => lenQ G CRm T c la * X.lN la) ∧ ∑' la, lenQ G CRm T c la * X.lN la = 0 := by
  have e : (fun la => lenQ G CRm T c la * X.lN la) = fun _ => (0 : ℝ) := by
    funext la
    rw [lenQ_of_ge G hj, zero_mul]
  rw [e]
  exact ⟨summable_zero, tsum_zero⟩
end Formalism.MainNotions.Gaps.EtaleWeightGaps
