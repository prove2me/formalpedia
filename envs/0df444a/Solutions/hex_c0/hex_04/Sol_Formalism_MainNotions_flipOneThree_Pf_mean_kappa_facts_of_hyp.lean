-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.mean_kappa_facts_of_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:26:22.192399+00:00
-- url     : https://prove2.me/submissions/e69a434e-7a63-4325-bb24-50a1a379fe22

import Definitions.hex_e1.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TwoHundredLeRadius
import Definitions.hex_3b.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorizationBoundMonoLattices
import Definitions.hex_a9.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LocalHypothesisOfGlobal
import Definitions.hex_6d.hex_f9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ThresholdFixedWeightFacts
import Theorems.hex_b7.hex_d4.Thm_Formalism_MainNotions_flipOneThree_Pf_jFacts_of
import Theorems.hex_48.hex_d0.Thm_Formalism_MainNotions_flipOneThree_Pf_cb_of
import Theorems.hex_1a.hex_d5.Thm_Formalism_MainNotions_flipOneThree_Pf_window_lower_bound_of_base
import Theorems.hex_a7.hex_b6.Thm_Formalism_MainNotions_flipOneThree_Pf_winA_of
import Theorems.hex_ed.hex_dc.Thm_Formalism_MainNotions_flipOneThree_Pf_winB_of
import Theorems.hex_fc.hex_9a.Thm_Formalism_MainNotions_flipOneThree_Pf_logl_of
import Theorems.hex_22.hex_2a.Thm_Formalism_MainNotions_flipOneThree_Pf_multiplicity_bound_nonneg
import Theorems.hex_ba.hex_71.Thm_Formalism_MainNotions_flipOneThree_Pf_multiplicity_bound_le_ratio
import Theorems.hex_02.hex_bf.Thm_Formalism_MainNotions_flipOneThree_Pf_base_of
import Theorems.hex_38.hex_c0.Thm_Formalism_MainNotions_flipOneThree_Pf_hyp_round


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {K : Cst} (hK : K.Pos) {CH : ℝ} (hCH : K.TM ≤ CH) {X : Dat} (h : X.Hyp K.C₀ CH) : MeanKappaNumericalFacts K X := by
  have hT : K.TLP ≤ CH := le_trans (le_max_left _ _) hCH
  have B := base_of K hK CH hT X h
  have J := jFacts_of hK hCH h B
  exact ⟨hyp_round hK hCH h B, cb_of B, by linarith [J.j3], window_lower_bound_of_base B J, winA_of B J, winB_of J,
    logl_of hK hCH h B, multiplicity_bound_nonneg K hK X, multiplicity_bound_le_ratio hK hCH B⟩
end Formalism.MainNotions.flipOneThree.Pf
