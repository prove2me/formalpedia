-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E4.dev_reduce
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:30:10.149226+00:00
-- url     : https://prove2.me/submissions/1332f0d2-4f2c-450d-b0a7-80c5893f7603

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_26.hex_b6.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_VanishingBelowDimensionRule
import Theorems.hex_0d.hex_f9.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_ev_shift
import Theorems.hex_bf.hex_80.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_chi_ev_zero
import Theorems.hex_75.hex_51.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_ann_le_sub
import Theorems.hex_44.hex_f8.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_admissible_mono_ideal
import Theorems.hex_75.hex_44.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_self_isGr
import Theorems.hex_4d.hex_7a.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_isHomSub_of_hom
import Theorems.hex_f2.hex_bb.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_le_ann_quo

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
theorem _root_.solution (hGr : RuleGr) (hIrr : RuleIrr) (hIso : RuleIso) (hShift : RuleShift)
    (hE1 : EulerAdditivityExactSequence) (hDev : RuleDev) {P : ℤ → Prop} (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b)) {k : ℕ} (X : HidaSetting k) (ts : List (Deg k × X.R))
    (F : X.Mod) (hv : Valid X.𝒜 ts) (hF : F.IsGr X.𝒜) (hA : admitted X.𝒜 ts F.Ann)
    (H : ∀ 𝔮 : Ideal X.R, IsRel X.𝒜 𝔮 → F.Ann ≤ 𝔮 →
      ∀ᶠ m in atTop, P (chi ts ((GMod.self X.𝒜).quo 𝔮) m)) :
    ∀ᶠ m in atTop, P (chi ts F m) := by
  obtain ⟨t, N, 𝔮, d, hN0, hNt, hhom, -, hstep⟩ := hDev k X F hF
  have key : ∀ i, i ≤ t → ∀ᶠ m in atTop, P (chi ts (F.sub (N i)) m) := by
    intro i
    induction i with
    | zero =>
      intro _
      have h1 : ∀ᶠ m in atTop, chi ts (F.sub (N 0)) m = 0 := by
        apply chi_ev_zero
        refine Eventually.of_forall fun m => ?_
        rw [hN0, Submodule.eq_bot_iff]
        intro x _
        have hx : ∀ x : (⊥ : Submodule X.R F.M), x = 0 :=
          fun x => Subtype.ext ((Submodule.mem_bot _).mp x.2)
        exact hx x
      filter_upwards [h1] with m hm
      rw [hm]
      exact h0
    | succ i ih =>
      intro hi
      obtain ⟨hp, hh, hle, ⟨ses⟩⟩ := hstep i hi
      have g1 := ((hGr k X F hF).1 (N i) (hhom i)).1
      have g2 := ((hGr k X F hF).1 (N (i + 1)) (hhom (i + 1))).1
      have g0 : ((GMod.self X.𝒜).quo (𝔮 i)).IsGr X.𝒜 :=
        ((hGr k X _ (self_isGr X.𝒜)).1 (𝔮 i) (isHomSub_of_hom X.𝒜 hh)).2
      have g3 : (((GMod.self X.𝒜).quo (𝔮 i)).shift (d i)).IsGr X.𝒜 := (hGr k X _ g0).2.1 (d i)
      have hs := hE1 k X ts _ _ _ hv g1 g2 g3 ses (admissible_mono_ideal X.𝒜 (ann_le_sub F _) hA)
      have hq : ∀ᶠ m in atTop, P (chi ts ((GMod.self X.𝒜).quo (𝔮 i)) m) := by
        by_cases hrel : Irr X.𝒜 ≤ 𝔮 i
        · have hz := chi_ev_zero ts _ (hIrr k X _ g0
            ⟨1, by rw [pow_one]; exact hrel.trans (le_ann_quo X.𝒜 (𝔮 i))⟩)
          filter_upwards [hz] with m hm
          rw [hm]
          exact h0
        · exact H (𝔮 i) ⟨hp, hh, hrel⟩ hle
      filter_upwards [hs, ih (Nat.le_of_succ_le hi), ev_shift (d i) hq] with m a b c
      rw [a]
      refine hadd _ _ b ?_
      rw [hShift]
      exact c
  filter_upwards [key t le_rfl] with m hm
  rwa [hIso k X ts _ _ (isoTop F (N t) hNt) m] at hm
end Formalism.MainNotions.V.Pf.V2.Calc.E4
