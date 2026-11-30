-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.shareRho_of_shareRhoT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:23:43.333901+00:00
-- url     : https://prove2.me/submissions/33a22ee3-bcb3-4c2c-a9dc-45cf5d4d67b7

import Definitions.hex_20.hex_df.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfRefinedInputs
import Definitions.hex_4c.hex_e7.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfInputs
import Theorems.hex_0f.hex_3a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_rqAtM_eq_zero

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
theorem _root_.solution {large₂ : SizeData₂ D} {G : GlobalFamilyData X ka wL wF} {S : Scal B} {CRm : ℝ} {T : ℕ} {c Ch Ah : ℝ} {d : ℕ}
    (hj : D.R.m ≤ j) (tQ : G.TiedQ large₂ S CRm T c Ch Ah) (h : ShareRhoT (D := D) (j := j) T G.rz G.rq d) :
    ShareRho (D := D) (j := j) T G.rz d := by
  unfold ShareRhoT at h
  unfold ShareRho
  rw [rqAtM_eq_zero hj tQ, Nat.cast_zero, zero_add] at h
  exact h
end Formalism.MainNotions.Gaps.EtaleWeightGaps
