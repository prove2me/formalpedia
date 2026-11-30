-- Prove2me | solution 1 for GlobalTheory.RestrMeas.IsCylProd.lintegral_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:00:15.51214+00:00
-- url     : https://prove2.me/submissions/5975bf86-4205-4d53-9674-6361824895e1

import Mathlib
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Theorems.hex_d6.hex_05.Thm_GlobalTheory_RestrMeas_iUnion_level
import Theorems.hex_8f.hex_8a.Thm_GlobalTheory_RestrMeas_directed_level
import Theorems.hex_40.hex_7e.Thm_GlobalTheory_RestrMeas_IsCylProd_setLIntegral_tensor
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
variable {fa : ∀ w, Ya w → ℝ≥0∞} {ff : ∀ v, Yf v → ℝ≥0∞}
namespace GlobalTheory.RestrMeas
namespace IsCylProd
theorem _root_.solution (hX : ∀ x, ∀ᶠ v in cofinite, pf v x ∈ K v) {S₀ : Finset V}
    (hS : ∀ v ∉ S₀, μf v (K v) = 1) (h1 : ∀ v ∉ S₀, ∀ y ∈ K v, ff v y = 1)
    (hfa : ∀ w, AEMeasurable (fa w) (μa w)) (hff : ∀ v, AEMeasurable (ff v) (μf v)) :
    ∫⁻ x, (∏ w, fa w (pa w x)) * ∏ᶠ v, ff v (pf v x) ∂μ =
      ⨆ (S : Finset V) (_ : S₀ ⊆ S), (∏ w, ∫⁻ y, fa w y ∂μa w) * ∏ v ∈ S, ∫⁻ y, ff v y ∂μf v := by
  rw [← setLIntegral_univ, ← iUnion_level hX S₀, setLIntegral_iUnion_of_directed _ (directed_level S₀), iSup_subtype']
  exact iSup_congr fun S => h.setLIntegral_tensor ha hf hK (fun v hv => hS v fun h' => hv (S.2 h'))
    (fun v hv => h1 v fun h' => hv (S.2 h')) hfa fun v _ => hff v
end IsCylProd
end GlobalTheory.RestrMeas
