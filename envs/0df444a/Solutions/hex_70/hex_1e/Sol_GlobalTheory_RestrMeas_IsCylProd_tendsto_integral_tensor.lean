-- Prove2me | solution 1 for GlobalTheory.RestrMeas.IsCylProd.tendsto_integral_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:59:02.156782+00:00
-- url     : https://prove2.me/submissions/1034da8a-e567-4ed7-b0b8-cb7088be7c80

import Mathlib
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Theorems.hex_ec.hex_48.Thm_GlobalTheory_RestrMeas_monotone_level
import Theorems.hex_57.hex_1d.Thm_GlobalTheory_RestrMeas_measurableSet_level
import Theorems.hex_3c.hex_4c.Thm_GlobalTheory_RestrMeas_IsCylProd_setIntegral_tensor
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.RestrMeas
variable {X W V : Type} {Ya : W → Type} {Yf : V → Type} {pa : ∀ w, X → Ya w} {pf : ∀ v, X → Yf v}
  {K : ∀ v, Set (Yf v)}
variable [MeasurableSpace X] [∀ w, MeasurableSpace (Ya w)] [∀ v, MeasurableSpace (Yf v)] [Countable V]
variable [Fintype W] {μa : ∀ w, Measure (Ya w)} {μf : ∀ v, Measure (Yf v)} {μ : Measure X}
  [∀ w, SigmaFinite (μa w)] [∀ v, SigmaFinite (μf v)]
variable (h : IsCylProd pa pf K μa μf μ) (ha : ∀ w, Measurable (pa w)) (hf : ∀ v, Measurable (pf v))
  (hK : ∀ v, MeasurableSet (K v))
include h ha hf hK
variable {𝕜 : Type} [RCLike 𝕜] {fa : ∀ w, Ya w → 𝕜} {ff : ∀ v, Yf v → 𝕜}
namespace GlobalTheory.RestrMeas
namespace IsCylProd
theorem _root_.solution (hX : ∀ x, ∀ᶠ v in cofinite, pf v x ∈ K v) {S₀ : Finset V}
    (hS : ∀ v ∉ S₀, μf v (K v) = 1) (h1 : ∀ v ∉ S₀, ∀ y ∈ K v, ff v y = 1)
    (hfa : ∀ w, Integrable (fa w) (μa w)) (hff : ∀ v, Integrable (ff v) (μf v))
    (hi : Integrable (fun x => (∏ w, fa w (pa w x)) * ∏ᶠ v, ff v (pf v x)) μ) :
    Tendsto (fun S : Finset V => (∏ w, ∫ y, fa w y ∂μa w) * ∏ v ∈ S, ∫ y, ff v y ∂μf v) atTop
      (𝓝 (∫ x, (∏ w, fa w (pa w x)) * ∏ᶠ v, ff v (pf v x) ∂μ)) := by
  have hu : ⋃ S : Finset V, {x | ∀ v ∉ S, pf v x ∈ K v} = univ :=
    eq_univ_of_forall fun x => mem_iUnion.2 (exists_finset_of_eventually (hX x))
  have := tendsto_setIntegral_of_monotone (measurableSet_level hf hK) monotone_level hi.integrableOn
  rw [hu, Measure.restrict_univ] at this
  refine this.congr' ((eventually_ge_atTop S₀).mono fun S hs => ?_)
  exact (h.setIntegral_tensor ha hf hK (fun v hv => hS v fun h' => hv (hs h'))
    (fun v hv => h1 v fun h' => hv (hs h')) hfa fun v _ => hff v).2
end IsCylProd
end GlobalTheory.RestrMeas
