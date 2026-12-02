-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.euler_additivity_of_rules
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T17:10:46.682897+00:00
-- url     : https://prove2.me/submissions/9e520c77-2220-43a8-8932-2c4e90f84eef

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_37.hex_c5.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityExactSequence
import Theorems.hex_11.hex_fc.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E1_annMap_gr
import Theorems.hex_3c.hex_c8.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E1_quotMap_gr
import Theorems.hex_c7.hex_83.Thm_P2M_Formalism_MainNotions_V_Pf_V2_Calc_E1_f_gr__6e9b12fa7aa5
import Theorems.hex_db.hex_68.Thm_P2M_Formalism_MainNotions_V_Pf_V2_Calc_E1_g_gr__dc3882b1b774
import Theorems.hex_7d.hex_ad.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E1_exact_ann_delta
import Theorems.hex_d3.hex_93.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E1_exact_delta_quot
import Theorems.hex_df.hex_a7.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E1_delta_gr
import Theorems.hex_09.hex_3e.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E1_annMap_f_inj
import Theorems.hex_fe.hex_9c.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E1_exact_ann
import Theorems.hex_ce.hex_c0.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E1_exact_quot
import Theorems.hex_92.hex_0f.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E1_quotMap_g_surj
import Theorems.hex_48.hex_44.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E1_ann_le_left
import Theorems.hex_db.hex_04.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E1_ann_le_right
import Theorems.hex_aa.hex_e5.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E1_ann_le_ann
import Theorems.hex_d2.hex_9b.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E1_mem_ann_ann
import Theorems.hex_04.hex_13.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E1_ann_le_quot
import Theorems.hex_bd.hex_7c.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E1_mem_ann_quot
import Theorems.hex_b5.hex_fb.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E1_adm_of_section_mem
import Theorems.hex_38.hex_7d.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E1_length_add
import Theorems.hex_be.hex_20.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E1_chi_sub_bot
import Theorems.hex_b7.hex_90.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E1_add_of_hom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
open E1
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution : RuleGr → RuleFin → RuleIso → EulerAdditivityExactSequence := by
  intro hGr hFin hIso k X ts
  induction ts with
  | nil =>
    intro F' F F'' _ hF' hF hF'' S hA
    filter_upwards [(hFin k X F hF).2 hA] with m hm
    simp only [chi]
    rw [length_add S m] at hm ⊢
    rw [ENat.toNat_add (fun h => hm (by rw [h, top_add])) (fun h => hm (by rw [h, add_top]))]
    push_cast
    rfl
  | cons p ts ih =>
    obtain ⟨d, s⟩ := p
    intro F' F F'' hV hF' hF hF'' S hA
    have hs : s ∈ X.𝒜 d := (hV (d, s) List.mem_cons_self).2
    have hV' : Valid X.𝒜 ts := fun p hp => hV p (List.mem_cons_of_mem _ hp)
    have ih' := fun A B C => ih A B C hV'
    obtain ⟨hq', ha'⟩ := (hGr k X F' hF').2.2 d s hs
    obtain ⟨hq, ha⟩ := (hGr k X F hF).2.2 d s hs
    obtain ⟨hq'', ha''⟩ := (hGr k X F'' hF'').2.2 d s hs
    have e1 := add_of_hom X hGr ts ih' ha' ha (annMap S.f s d) (annMap_gr _ (f_gr' S) s d)
      (adm_of_section_mem s d X.𝒜 hA ((ann_le_left S).trans (ann_le_ann s d F')) (mem_ann_ann s d F'))
    have e2 := add_of_hom X hGr ts ih' ha ha'' (annMap S.g s d) (annMap_gr _ (g_gr' S) s d)
      (adm_of_section_mem s d X.𝒜 hA (ann_le_ann s d F) (mem_ann_ann s d F))
    have e3 := add_of_hom X hGr ts ih' ha'' hq' (delta S s d)
      (delta_gr S s d (fun m x hx => hF.smul_mem hs hx))
      (adm_of_section_mem s d X.𝒜 hA ((ann_le_right S).trans (ann_le_ann s d F'')) (mem_ann_ann s d F''))
    have e4 := add_of_hom X hGr ts ih' hq' hq (quotMap S.f s) (quotMap_gr _ (f_gr' S) s)
      (adm_of_section_mem s d X.𝒜 hA ((ann_le_left S).trans (ann_le_quot s F')) (mem_ann_quot s F'))
    have e5 := add_of_hom X hGr ts ih' hq hq'' (quotMap S.g s) (quotMap_gr _ (g_gr' S) s)
      (adm_of_section_mem s d X.𝒜 hA (ann_le_quot s F) (mem_ann_quot s F))
    filter_upwards [e1, e2, e3, e4, e5] with m e1 e2 e3 e4 e5
    simp only [chi]
    rw [chi_sub_bot ts _ _ (LinearMap.ker_eq_bot.2 (annMap_f_inj S s d)), zero_add,
      ← LinearMap.exact_iff.1 (exact_ann S s d)] at e1
    rw [← LinearMap.exact_iff.1 (exact_ann_delta S s d)] at e2
    rw [← LinearMap.exact_iff.1 (exact_delta_quot S s d)] at e3
    rw [← LinearMap.exact_iff.1 (exact_quot S s)] at e4
    rw [hIso k X ts _ _ (topIso _ _ (LinearMap.range_eq_top.2 (quotMap_g_surj S s))) m] at e5
    linarith
end Formalism.MainNotions.V.Pf.V2.Calc
