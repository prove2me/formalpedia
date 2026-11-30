-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_dominated_d1af5dd018ee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:54:17.973058+00:00
-- url     : https://prove2.me/submissions/591dc804-8744-4d33-8503-6d7c3d71464e

import Mathlib
import Definitions.hex_c6.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTer
import Definitions.hex_db.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinEqAmple
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Theorems.hex_30.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_locIn_6a2007de8134
import Theorems.hex_fc.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_num_mem_of_eq_748bc312907f
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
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
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
variable {N N' : ℕ}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (B A : Subalgebra S Ω) (p : Ideal B) [hp : p.IsPrime] (hAZ : A ≤ fracSub B p) :
    ∃ q : Ideal A, q.IsPrime ∧ IndefiniteRowSideFullHecke.Kleiman2.locIn A q ≤ IndefiniteRowSideFullHecke.Kleiman2.locIn B p ∧
      ∀ a ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn A q, a⁻¹ ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn B p → a⁻¹ ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn A q := by
  have h1p := one_not_mem_of_prime hp
  have hA1 : ∀ w : A, ∃ r t : B, t ∉ p ∧ (w : Ω) = r / t := fun w => hAZ w.2
  let q : Ideal A :=
    { carrier := {w | ∃ u v : B, u ∈ p ∧ v ∉ p ∧ (w : Ω) = u / v}
      zero_mem' := ⟨0, 1, p.zero_mem, h1p, by simp⟩
      add_mem' := by
        rintro w w' ⟨u, v, hu, hv, hw⟩ ⟨u', v', hu', hv', hw'⟩
        refine ⟨u * v' + v * u', v * v', p.add_mem (p.mul_mem_right _ hu) (p.mul_mem_left _ hu'),
          fun h => (hp.mem_or_mem h).elim hv hv', ?_⟩
        push_cast
        rw [hw, hw', div_add_div _ _ (coe_ne_zero_of_not_mem hv) (coe_ne_zero_of_not_mem hv')]
      smul_mem' := by
        rintro c w ⟨u, v, hu, hv, hw⟩
        obtain ⟨r, t, ht, hrt⟩ := hA1 c
        refine ⟨r * u, t * v, p.mul_mem_left _ hu, fun h => (hp.mem_or_mem h).elim ht hv, ?_⟩
        rw [smul_eq_mul]
        push_cast
        rw [hw, hrt, div_mul_div_comm] }
  have hq_not : ∀ (w : A) (r t : B), t ∉ p → (w : Ω) = r / t → w ∉ q → r ∉ p :=
    fun w r t ht hw hwq hr => hwq ⟨r, t, hr, ht, hw⟩
  have hq_mem : ∀ (w : A) (r t : B), t ∉ p → (w : Ω) = r / t → w ∈ q → r ∈ p := by
    rintro w r t ht hw ⟨u, v, hu, hv, hw'⟩
    exact num_mem_of_eq hv ht (hw'.symm.trans hw) hu
  have hqp : q.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro hq
      have : (1 : A) ∈ q := hq ▸ Submodule.mem_top
      exact h1p (hq_mem 1 1 1 h1p (by simp) this)
    · intro w w' hww
      obtain ⟨r, t, ht, hw⟩ := hA1 w
      obtain ⟨r', t', ht', hw'⟩ := hA1 w'
      have := hq_mem (w * w') (r * r') (t * t') (fun h => (hp.mem_or_mem h).elim ht ht')
        (by push_cast; rw [hw, hw', div_mul_div_comm]) hww
      rcases hp.mem_or_mem this with h | h
      · exact Or.inl ⟨r, t, h, ht, hw⟩
      · exact Or.inr ⟨r', t', h, ht', hw'⟩
  refine ⟨q, hqp, ?_, ?_⟩
  · intro u hu
    obtain ⟨c', d, hd, rfl⟩ := mem_locIn.mp hu
    obtain ⟨r, t, ht, hc'⟩ := hA1 c'
    obtain ⟨r', t', ht', hd'⟩ := hA1 d
    have hr' : r' ∉ p := hq_not d r' t' ht' hd' hd
    refine mem_locIn.mpr ⟨r * t', t * r', fun h => (hp.mem_or_mem h).elim ht hr', ?_⟩
    rw [hc', hd', div_div_div_eq]
    push_cast
    rfl
  · intro a ha hinv
    obtain ⟨c', d, hd, rfl⟩ := mem_locIn.mp ha
    by_cases hc0 : (c' : Ω) = 0
    · rw [hc0, zero_div, inv_zero]
      exact zero_mem _
    have hcq : c' ∉ q := by
      intro hcq
      obtain ⟨r, t, ht, hc'⟩ := hA1 c'
      have hr : r ∈ p := hq_mem c' r t ht hc' hcq
      obtain ⟨r', t', ht', hd'⟩ := hA1 d
      have hr' : r' ∉ p := hq_not d r' t' ht' hd' hd
      obtain ⟨e, f, hf, hef⟩ := mem_locIn.mp hinv
      have hr0 : (r : Ω) ≠ 0 := by
        intro h0; apply hc0; rw [hc', h0, zero_div]
      have ht0 := coe_ne_zero_of_not_mem ht
      have ht'0 := coe_ne_zero_of_not_mem ht'
      have hf0 := coe_ne_zero_of_not_mem hf
      have key : r' * t * f = e * (t' * r) := by
        apply Subtype.ext
        rw [inv_div, hc', hd', div_div_div_eq, div_eq_div_iff (mul_ne_zero ht'0 hr0) hf0] at hef
        push_cast
        linear_combination hef
      have : r' * t * f ∈ p := key ▸ p.mul_mem_left _ (p.mul_mem_left _ hr)
      rcases hp.mem_or_mem this with h | h
      · rcases hp.mem_or_mem h with h | h
        · exact hr' h
        · exact ht h
      · exact hf h
    rw [inv_div]
    exact mem_locIn.mpr ⟨d, c', hcq, rfl⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
