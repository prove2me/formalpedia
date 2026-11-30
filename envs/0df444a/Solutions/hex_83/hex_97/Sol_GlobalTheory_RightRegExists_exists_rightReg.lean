-- Prove2me | solution 1 for GlobalTheory.RightRegExists.exists_rightReg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:29:56.291138+00:00
-- url     : https://prove2.me/submissions/08e3d4d9-70a7-4e3b-b2cf-eab250a73b2a

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
import Definitions.hex_79.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariant
import Definitions.hex_e2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AestronglyMeasurableCompRep
import Definitions.hex_0c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRightTranslation
import Theorems.hex_83.hex_c7.Thm_GlobalTheory_RightRegExists_exists_rightTranslation
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_32.hex_85.Thm_GlobalTheory_AdelicUnimod_adelic_unimodular
import Theorems.hex_1e.hex_19.Thm_GlobalTheory_CongTop_adelic_topology
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_RatDiscrete_rational_points
import Theorems.hex_1d.hex_2a.Thm_GlobalTheory_RightRegFund_continuous_map
import Theorems.hex_f2.hex_32.Thm_GlobalTheory_RightRegFund_map_mul
import Theorems.hex_31.hex_42.Thm_GlobalTheory_RightRegFund_map_one
import Theorems.hex_f9.hex_7f.Thm_GlobalTheory_RightRegFund_norm_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.RightRegExists
open GlobalTheory.RightRegFund
namespace GlobalTheory.RightRegExists
theorem _root_.solution : ∀ (I : AutInst) (μf : Measure I.Gf) [μf.IsHaarMeasure] [SigmaFinite μf] (fund : Set I.GA), I.IsFundDom (I.muA μf) fund → ∃ R : I.GA → (I.L2 μf fund →L[ℂ] I.L2 μf fund), I.IsRightReg μf fund R ∧ R 1 = ContinuousLinearMap.id ℂ _ ∧ (∀ x y, R (x * y) = (R x).comp (R y)) ∧ (∀ x F, ‖R x F‖ = ‖F‖) ∧ ∀ F, Continuous fun x => R x F := by
  intro I μf _ _ fund hfund
  obtain ⟨hT, hL, hS, -⟩ := GlobalTheory.CongTop.adelic_topology I
  obtain ⟨Γ, hΓ, hc, -, hfd⟩ := GlobalTheory.RatDiscrete.rational_points I
  obtain ⟨hl, hrt, -⟩ := GlobalTheory.AdelicUnimod.adelic_unimodular I μf
  have hD := hfd μf fund hfund
  have : BorelSpace I.GA := inferInstance
  have : (I.muA μf).IsMulLeftInvariant := ⟨hl⟩
  have : (I.muA μf).IsMulRightInvariant := ⟨hrt⟩
  have : IsFiniteMeasureOnCompacts (I.muA μf) := by
    unfold AutInst.muA; infer_instance
  have hr : ∀ y, ∃ γ : Γ, I.rep fund y = (γ : I.GA) * y ∧ I.rep fund y ∈ fund := by
    intro y
    have h := hfund.2.1 y
    have e : I.rep fund y = h.choose * y := by
      unfold AutInst.rep; exact dif_pos h
    have hm : h.choose ∈ (Γ : Set I.GA) := by
      have k := h.choose_spec.1
      generalize h.choose = z at k ⊢
      rw [hΓ]; exact k
    exact ⟨⟨h.choose, hm⟩, e, e ▸ h.choose_spec.2⟩
  choose R hR using exists_rightTranslation hD hfund.1 hr
  exact ⟨R, hR, RightRegFund.map_one hD hfund.1 hr hR, RightRegFund.map_mul hD hfund.1 hr hR,
    norm_map hD hfund.1 hr hR, continuous_map hD hfund.1 hr hR⟩
end GlobalTheory.RightRegExists
