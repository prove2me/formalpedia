-- Prove2me | solution 1 for GlobalTheory.lintegral_eq_lintegral_quotMeasure_tsum
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T07:34:11.977394+00:00
-- url     : https://prove2.me/submissions/5a9282e8-cf01-4bc3-a871-034a8becc344

import Mathlib
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsFundamentalDomainAndQuotMeasureEq
import Theorems.hex_43.hex_bd.Thm_GlobalTheory_isAEOrbitSection_of_isFundamentalDomain_of_surjective
import Theorems.hex_14.hex_2e.Thm_GlobalTheory_isFundamentalDomain_of_orbitSection
import Theorems.hex_63.hex_72.Thm_GlobalTheory_IsAEOrbitSection_isFundamentalDomain
import Theorems.hex_e3.hex_39.Thm_GlobalTheory_measure_fixed_eq_zero_of_isFundamentalDomain
import Theorems.hex_8c.hex_c2.Thm_GlobalTheory_quotMeasure_univ_le
import Theorems.hex_74.hex_fa.Thm_GlobalTheory_IsAEOrbitSection_map_restrict_eq
import Theorems.hex_e9.hex_a6.Thm_GlobalTheory_IsAEOrbitSection_measurePreserving_mk
import Theorems.hex_1a.hex_41.Thm_GlobalTheory_IsAEOrbitSection_quotMeasure_apply
import Theorems.hex_71.hex_f8.Thm_GlobalTheory_IsAEOrbitSection_quotMeasure_univ
import Theorems.hex_92.hex_19.Thm_GlobalTheory_IsAEOrbitSection_measure_eq
import Theorems.hex_0d.hex_04.Thm_GlobalTheory_IsAEOrbitSection_lintegral_quotMeasure
import Theorems.hex_cf.hex_f2.Thm_GlobalTheory_IsAEOrbitSection_integral_quotMeasure
import Theorems.hex_a1.hex_14.Thm_GlobalTheory_IsAEOrbitSection_integrable_quotMeasure_iff
import Theorems.hex_73.hex_fa.Thm_GlobalTheory_IsAEOrbitSection_quotMeasure_apply_eq_zero_iff
import Theorems.hex_e5.hex_a5.Thm_GlobalTheory_IsAEOrbitSection_quotMeasure_eq_zero_iff
import Theorems.hex_9b.hex_8f.Thm_GlobalTheory_IsAEOrbitSection_quotMeasure_image_le
import Theorems.hex_ea.hex_50.Thm_GlobalTheory_IsAEOrbitSection_sigmaFinite_quotMeasure
import Theorems.hex_f1.hex_0f.Thm_GlobalTheory_quotMeasure_univ_eq_covolume

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Topology Filter
open scoped Pointwise ENNReal
open GlobalTheory
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] {μ : Measure X}
variable [Countable G] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ]
namespace GlobalTheory
theorem _root_.solution [h : HasFundamentalDomain G X μ] {f : X → ℝ≥0∞}
    (hf : Measurable f) {F : Quotient (MulAction.orbitRel G X) → ℝ≥0∞}
    (hF : ∀ x, F (Quotient.mk _ x) = ∑' g : G, f (g • x)) :
    ∫⁻ x, f x ∂μ = ∫⁻ q, F q ∂quotMeasure G μ := by
  obtain ⟨D, hD⟩ := h.ExistsIsFundamentalDomain
  have hm : ∀ g : G, Measurable fun x => f (g • x) := fun g => hf.comp (measurable_const_smul g)
  have hFm : Measurable F := by
    refine measurable_from_quotient.2 ?_
    have : F ∘ Quotient.mk'' = fun x => ∑' g : G, f (g • x) := funext hF
    rw [this]
    exact Measurable.tsum hm
  rw [(isAEOrbitSection_of_isFundamentalDomain hD).lintegral_quotMeasure hFm.aemeasurable,
    hD.lintegral_eq_tsum'' f, ← lintegral_tsum fun g => (hm g).aemeasurable]
  simp only [hF]
end GlobalTheory
