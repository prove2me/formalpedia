-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.ruleUB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:06:31.950166+00:00
-- url     : https://prove2.me/submissions/29455efb-5d01-4c1a-9752-ccf80986ba30

import Definitions.hex_e8.hex_de.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RulePos
import Definitions.hex_56.hex_89.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleUB
import Theorems.hex_f8.hex_04.Thm_Formalism_MainNotions_V_Pf_V2_Calc_UB_ann_sup_le_ann
import Theorems.hex_44.hex_f8.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_admissible_mono_ideal
import Theorems.hex_13.hex_df.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_admissible_tail_of_cons_mem
import Theorems.hex_bb.hex_38.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_ann_sup_le_quot
import Theorems.hex_61.hex_5d.Thm_Formalism_MainNotions_V_Pf_V2_Calc_ruleGr
import Theorems.hex_09.hex_a8.Thm_Formalism_MainNotions_V_Pf_V2_Calc_rulePos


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
open E4
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution : RuleUB := by
  intro k X ts us
  induction ts with
  | nil =>
    intro F _ _ _
    exact Eventually.of_forall fun m => le_rfl
  | cons p ts ih =>
    obtain ⟨d, s⟩ := p
    intro F hv hF hA
    have hv' : Valid X.𝒜 (ts ++ us) := fun p hp => hv p (List.mem_cons_of_mem _ hp)
    have hs : s ∈ X.𝒜 d := (hv (d, s) List.mem_cons_self).2
    have hA' : admitted X.𝒜 (ts ++ us) (F.Ann ⊔ Ideal.span {s}) := admissible_tail_of_cons_mem X.𝒜 hA
    obtain ⟨g1, g2⟩ := (ruleGr k X F hF).2.2 d s hs
    have h1 := ih (F.quot s) hv' g1 (admissible_mono_ideal X.𝒜 (ann_sup_le_quot F s) hA')
    have h2 := rulePos k X (ts ++ us) (F.ann s d) hv' g2 (admissible_mono_ideal X.𝒜 (UB.ann_sup_le_ann F s d) hA')
    filter_upwards [h1, h2] with m a b
    show chi (ts ++ us) (F.quot s) m - chi (ts ++ us) (F.ann s d) m ≤ chi us ((F.quot s).quots ts) m
    linarith
end Formalism.MainNotions.V.Pf.V2.Calc
