-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.poly_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:16:06.307672+00:00
-- url     : https://prove2.me/submissions/e4d6c114-156e-4c04-8ce2-15f3a999a381

import Definitions.hex_62.hex_57.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_NonvanishingSectionCondition
import Definitions.hex_2c.hex_eb.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PolyConstantLeZBasePowFour
import Definitions.hex_1b.hex_37.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FourthHypothesisOfParams
import Theorems.hex_72.hex_37.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_lk_bounds
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_bd.hex_be.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Bs_PP_ge
import Theorems.hex_84.hex_bd.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_eRR
import Theorems.hex_55.hex_a6.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_f_ge
import Theorems.hex_f0.hex_4b.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_growth_at_one_eq_zBase
import Theorems.hex_54.hex_4d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_polyA
import Theorems.hex_c9.hex_f2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_rn_of
import Theorems.hex_8b.hex_a0.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_zBase_pow_twelve_le
import Theorems.hex_45.hex_bd.Thm_Formalism_MainNotions_WeightFamilies_PPv_rec
import Theorems.hex_47.hex_c5.Thm_P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_dimY_pos__8ad1f21befef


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
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Num
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L}
variable (T : ParamsT D L P) (S : SizesAt L) (hZ : 10 ^ 60 ≤ zBase L)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Num
theorem _root_.solution (B : WeightFamilies.Prov D) (hOb : WeightFamilies.Obound B L 1 2) :
    PolyDom (j := D.R.m) D B L Kc0 (NonvanishingSectionCondition T) T.CP T.eP 2 1 2 1 1 0 (1 / 2) (1 / 2) 0
      (WeightFamilies.PPv D L 1 1 * (1 + Real.log (runOf T S hZ).ka.size)) (runOf T S hZ).ka := by
  have hR := rn_of T S hZ
  have hZ1 : (1 : ℝ) ≤ zBase L := le_trans (by norm_num) hZ
  have hPP := hR.toBs.PP_ge
  have hPP60 : (100 : ℝ) ≤ T.PP := le_trans (by norm_num) hPP
  have hf : (8 : ℝ) ≤ D.R.f := by exact_mod_cast f_ge D
  have hDp : (1 : ℝ) ≤ (T.Dp : ℝ) := by
    have := Inh.dimY_pos' D (Inh.h1m D)
    rw [dm_eq T] at this
    exact_mod_cast this
  obtain ⟨l1, l2⟩ := lk_bounds T S hZ
  obtain ⟨p1, p2⟩ := polyA hZ (zBase_pow_twelve_le T hZ1) (growthZero_le_thirty_zBase P) (PO_le L) l1 l2 hDp
  have hPP2 : T.PP ≤ T.PP ^ 2 := by nlinarith
  refine ⟨le_rfl, by norm_num, le_rfl, by norm_num, growthZero_nonneg L, hOb, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, le_rfl, le_rfl,
    le_rfl, ?_⟩
  · show WeightFamilies.RRv D 2 * D.host.rdE ^ 2 ≤ WeightFamilies.RRv D 2 ^ 2
    rw [eRR]; exact le_of_eq (by ring)
  · rw [WeightFamilies.PPv_rec T]; linarith
  · rw [WeightFamilies.PPv_rec T]
    show 4 * (10 : ℝ) ≤ _
    nlinarith
  · rw [WeightFamilies.PPv_rec T]; linarith
  · rw [WeightFamilies.PPv_rec T]; linarith
  · rw [WeightFamilies.PPv_rec T, growth_at_one_eq_zBase]
    exact p1
  · rw [WeightFamilies.PPv_rec T, growth_at_one_eq_zBase, dm_eq T]
    exact p2
  · rw [WeightFamilies.PPv_rec T]; linarith
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Num
