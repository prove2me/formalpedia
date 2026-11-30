-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E4.prime_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:30:37.721398+00:00
-- url     : https://prove2.me/submissions/65f66c57-a447-49a2-879e-fd5ca738611c

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_26.hex_b6.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_VanishingBelowDimensionRule
import Theorems.hex_44.hex_f8.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_admissible_mono_ideal
import Theorems.hex_13.hex_df.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_admissible_tail_of_cons_mem
import Theorems.hex_75.hex_44.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_self_isGr
import Theorems.hex_4d.hex_7a.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_isHomSub_of_hom
import Theorems.hex_f2.hex_bb.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_le_ann_quo
import Theorems.hex_da.hex_68.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_zero_on_quo
import Theorems.hex_97.hex_2d.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_exists_sec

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
open Formalism.MainNotions.V.Pf.V2.Calc.E4
namespace Formalism.MainNotions.V.Pf.V2.Calc.E4
theorem _root_.solution (hGr : RuleGr) (hIso : RuleIso) (hNzd : RuleNzd) (hE1 : EulerAdditivityExactSequence) {k : ℕ}
    (X : HidaSetting k) (𝔮 : Ideal X.R) (hq : IsRel X.𝒜 𝔮) (d : Deg k) (s : X.R)
    (ts : List (Deg k × X.R)) (hv : Valid X.𝒜 ((d, s) :: ts)) (hA : admitted X.𝒜 ((d, s) :: ts) 𝔮) :
    ∃ σ ∈ X.𝒜 d, σ ∉ 𝔮 ∧ admitted X.𝒜 ts (𝔮 ⊔ Ideal.span {σ}) ∧
      ∀ᶠ m in atTop, chi ((d, s) :: ts) ((GMod.self X.𝒜).quo 𝔮) m
        = chi ts (((GMod.self X.𝒜).quo 𝔮).quot σ) m := by
  obtain ⟨hd, hs⟩ := hv (d, s) List.mem_cons_self
  have hv' : Valid X.𝒜 ts := fun p hp => hv p (List.mem_cons_of_mem _ hp)
  by_cases hsq : s ∈ 𝔮
  · obtain ⟨σ, hσ, hn⟩ := exists_sec X.𝒜 hq hd
    have hA' : admitted X.𝒜 ts 𝔮 := by
      refine admissible_mono_ideal X.𝒜 ?_ (admissible_tail_of_cons_mem X.𝒜 hA)
      exact sup_le le_rfl ((Ideal.span_singleton_le_iff_mem _).mpr hsq)
    refine ⟨σ, hσ, hn, admissible_mono_ideal X.𝒜 le_sup_left hA', ?_⟩
    have g0 : ((GMod.self X.𝒜).quo 𝔮).IsGr X.𝒜 :=
      ((hGr k X _ (self_isGr X.𝒜)).1 𝔮 (isHomSub_of_hom X.𝒜 hq.hom)).2
    have g1 := (hGr k X _ g0).2.1 d
    have g2 := ((hGr k X _ g0).2.2 d σ hσ).1
    have hs := hE1 k X ts _ _ _ hv' g1 g0 g2 (sesMul X.𝒜 hq.prime hq.hom hσ hn)
      (admissible_mono_ideal X.𝒜 (le_ann_quo X.𝒜 𝔮) hA')
    filter_upwards [hs] with m hm
    have e1 := hIso k X ts _ _ (isoQuot ((GMod.self X.𝒜).quo 𝔮) s (zero_on_quo X.𝒜 hsq)) m
    have e2 := hIso k X ts _ _ (isoAnn ((GMod.self X.𝒜).quo 𝔮) s d (zero_on_quo X.𝒜 hsq)) m
    show chi ts (((GMod.self X.𝒜).quo 𝔮).quot s) m - chi ts (((GMod.self X.𝒜).quo 𝔮).ann s d) m = _
    rw [← e1, e2, hm]
    ring
  · refine ⟨s, hs, hsq, admissible_tail_of_cons_mem X.𝒜 hA, Eventually.of_forall fun m => ?_⟩
    exact hNzd k X ts _ d s (nzd_on_quo X.𝒜 hq.prime hsq) m
end Formalism.MainNotions.V.Pf.V2.Calc.E4
