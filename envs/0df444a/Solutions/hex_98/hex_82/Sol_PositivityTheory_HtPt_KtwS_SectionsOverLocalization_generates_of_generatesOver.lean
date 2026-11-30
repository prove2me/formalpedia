-- Prove2me | solution 1 for PositivityTheory.HtPt.KtwS.SectionsOverLocalization.generates_of_generatesOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:07:19.269202+00:00
-- url     : https://prove2.me/submissions/59b40d9c-c5d7-4bf9-a727-eab0539fb3e5

import Mathlib
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_e2.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosedLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_5a.hex_8c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsAmpleBaseLocalizationEq
import Theorems.hex_0b.hex_0a.Thm_PositivityTheory_HtPt_KtwS_SectionsOverLocalization_mem_sub_of_mem_secs
import Theorems.hex_e5.hex_94.Thm_PositivityTheory_HtPt_KtwS_SectionsOverLocalization_mem_span_of_generatesOver
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.KtwS PositivityTheory.HtPt.KtwS.SectionsOverLocalization
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
namespace PositivityTheory.HtPt.KtwS.SectionsOverLocalization
theorem _root_.solution (Q : Kleiman.LineBundle S x) (n : ℤ) {m : ℕ} (s : Fin m → Ω)
    (hgen : IsGraphGen Q n s) {n' : ℕ} (x' : Fin n' → Ω)
    (hgo : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.GeneratesOver S (graphVec x s) (graphDeg n) x')
    (hsecs : ∀ l, x' l ∈ Q.secs) (I : Kleiman.Chart x) :
    Submodule.span (Kleiman.chartRing S x I) (Set.range x') = Q.sub I := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact mem_sub_of_mem_secs (hsecs l) I
  · intro t ht
    obtain ⟨i, hiI⟩ := I.2.1
    have hi : x i ≠ 0 := (Kleiman.mem_support x).mp (I.2.2 hiI)
    have hsub : (Kleiman.singleChart hi).1 ⊆ I.1 := Finset.singleton_subset_iff.mpr hiI
    obtain ⟨a, ⟨v, hv⟩, hat⟩ := (Q.mem_iff (Kleiman.singleChart hi) I hsub t).mp ht
    have h1 := mem_span_of_generatesOver Q n s hgen x' hgo hi hat
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h1
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun l => (↑v⁻¹ : Kleiman.chartRing S x I) * Kleiman.chartIncl hsub (c l), ?_⟩
    have hvv : ((↑v⁻¹ : Kleiman.chartRing S x I) : Ω) * (a : Ω) = 1 := by
      have h2 := congrArg Subtype.val v.inv_mul
      rw [hv] at h2
      simp only [Subalgebra.coe_mul, Subalgebra.coe_one] at h2
      exact h2
    simp only [Subalgebra.smul_def, smul_eq_mul] at hc ⊢
    calc ∑ l, ((↑v⁻¹ * Kleiman.chartIncl hsub (c l) : Kleiman.chartRing S x I) : Ω) * x' l
        = ((↑v⁻¹ : Kleiman.chartRing S x I) : Ω) * ∑ l, (c l : Ω) * x' l := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [Subalgebra.coe_mul]
          rw [mul_assoc]
          rfl
      _ = t := by rw [hc, ← mul_assoc, hvv, one_mul]
end PositivityTheory.HtPt.KtwS.SectionsOverLocalization
