-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.euler_rule_two_of_graded_finite_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T16:57:23.490745+00:00
-- url     : https://prove2.me/submissions/bbef8784-1181-478e-9498-fc5be2474dff

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_9b.hex_14.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerIndependenceOfOrder
import Theorems.hex_f8.hex_10.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E2_secs_perm
import Theorems.hex_9d.hex_6d.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E2_admissible_tail_of_cons_mem
import Theorems.hex_be.hex_8a.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E2_ann_le_quot
import Theorems.hex_84.hex_2c.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E2_self_mem_quot
import Theorems.hex_70.hex_4a.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E2_ann_le_ann
import Theorems.hex_3a.hex_2e.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E2_self_mem_ann
import Theorems.hex_38.hex_10.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E2_swap_eq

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
open E2
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution : RuleGr → RuleFin → RuleIso → EulerAdditivityExactSequence → EulerIndependenceOfOrder := by
  intro hGr _ hIso hE1 k X ts ts' F hV hp
  induction hp generalizing F with
  | nil => intro _ _; exact Eventually.of_forall (fun _ => rfl)
  | cons x hp ih =>
    obtain ⟨d, s⟩ := x
    intro hF hA
    have hs : s ∈ X.𝒜 d := (hV (d, s) (List.mem_cons_self ..)).2
    have hl : Valid X.𝒜 _ := fun p hp' => hV p (List.mem_cons_of_mem _ hp')
    have hq := (hGr k X F hF).2.2 d s hs
    have e1 := ih (F.quot s) hl hq.1 (admissible_tail_of_cons_mem X.𝒜 hA (ann_le_quot F s) (self_mem_quot F s))
    have e2 := ih (F.ann s d) hl hq.2 (admissible_tail_of_cons_mem X.𝒜 hA (ann_le_ann F s d) (self_mem_ann F s d))
    filter_upwards [e1, e2] with m h1 h2
    simp only [chi, h1, h2]
  | swap x y l =>
    obtain ⟨d', t⟩ := x
    obtain ⟨d, s⟩ := y
    intro hF hA
    have hs : s ∈ X.𝒜 d := (hV (d, s) (List.mem_cons_self ..)).2
    have ht : t ∈ X.𝒜 d' := (hV (d', t) (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2
    have hl : Valid X.𝒜 l :=
      fun p hp' => hV p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp'))
    exact swap_eq hGr hIso hE1 X l F hF hs ht hl hA
  | @trans l₁ l₂ l₃ hp1 hp2 ih1 ih2 =>
    intro hF hA
    have hV2 : Valid X.𝒜 l₂ := fun p hp' => hV p (hp1.mem_iff.2 hp')
    have hA2 : admitted X.𝒜 l₂ F.Ann := by
      obtain ⟨N, hN⟩ := hA
      exact ⟨N, by rw [← secs_perm hp1]; exact hN⟩
    filter_upwards [ih1 F hV hF hA, ih2 F hV2 hF hA2] with m h1 h2
    rw [h1, h2]
end Formalism.MainNotions.V.Pf.V2.Calc
