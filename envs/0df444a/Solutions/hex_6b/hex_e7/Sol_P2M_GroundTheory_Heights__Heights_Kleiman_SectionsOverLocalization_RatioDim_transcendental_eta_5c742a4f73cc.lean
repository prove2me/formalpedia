-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RatioDim_transcendental_eta_5c742a4f73cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:26:58.420455+00:00
-- url     : https://prove2.me/submissions/921d7c58-5e32-4987-9e6a-e32fc1b727c9

import Mathlib
import Definitions.hex_68.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestFurther
import Definitions.hex_ba.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RenameBaseHomogeneousComponent
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_60.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsAlgebraicAdjoin
import Theorems.hex_72.hex_05.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RatioDim_phi_apply_ef7654e29443
import Theorems.hex_fb.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RatioDim_map_eq_zero_iff_b63852e89560
import Theorems.hex_12.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RatioDim_isMultiHomog_term_626d82d2c703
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
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RatioDim
attribute [local instance] graphIdxFintype
variable {k : Type} [Field k] {N m : ℕ}
variable (W : Ideal (NumbersDVR.MRing (graphIdx N m) k))
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RatioDim
theorem _root_.solution [W.IsPrime] (hH : NumbersDVR.IsMultiHomogIdeal W) (j : Fin m)
    (hj : (X ⟨Sum.inr (), j⟩ : NumbersDVR.MRing (graphIdx N m) k) ∉ W) :
    Transcendental (phi W).range (eta W j) := by
  classical
  rw [transcendental_iff]
  intro p hp
  have hq : ∀ c, ∃ f, phi W f = ((p.coeff c : (phi W).range) :
      FractionRing (NumbersDVR.MRing (graphIdx N m) k ⧸ W)) := fun c => (p.coeff c).2
  choose f hf using hq
  set Y := (X ⟨Sum.inr (), j⟩ : NumbersDVR.MRing (graphIdx N m) k) with hY
  set s := p.support
  set G := ∑ c ∈ s, ∑ d ∈ Finset.range ((f c).totalDegree + 1),
    baseRen k N m (homogeneousComponent d (f c)) * Y ^ c with hGdef
  have hGc : ∀ c, ∑ d ∈ Finset.range ((f c).totalDegree + 1),
      baseRen k N m (homogeneousComponent d (f c)) * Y ^ c = baseRen k N m (f c) * Y ^ c := by
    intro c
    rw [← Finset.sum_mul, ← map_sum, sum_homogeneousComponent]

  have hG : G ∈ W := by
    rw [← map_eq_zero_iff W, ← hp, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, hGdef]
    simp only [hGc, map_sum, map_mul, map_pow]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← phi_apply, hf c]
    rfl

  have hcomp : ∀ c ∈ s, ∀ d ∈ Finset.range ((f c).totalDegree + 1),
      weightedHomogeneousComponent (NumbersDVR.blockWeight (graphIdx N m)) (bideg d c) G =
        baseRen k N m (homogeneousComponent d (f c)) * Y ^ c := by
    intro c hc d hd
    rw [hGdef, map_sum, Finset.sum_eq_single c, map_sum, Finset.sum_eq_single d]
    · exact (isMultiHomog_term (f c) d c j).weightedHomogeneousComponent_same
    · intro d' _ hne
      refine (isMultiHomog_term (f c) d' c j).weightedHomogeneousComponent_ne _ fun e => hne ?_
      have := congrFun e (Sum.inl ())
      simp only [bideg, Sum.elim_inl] at this
      omega
    · intro h
      exact absurd hd h
    · intro c' _ hne
      rw [map_sum]
      refine Finset.sum_eq_zero fun d' _ => ?_
      refine (isMultiHomog_term (f c') d' c' j).weightedHomogeneousComponent_ne _ fun e => hne ?_
      have := congrFun e (Sum.inr ())
      simp only [bideg, Sum.elim_inr] at this
      omega
    · intro h
      exact absurd hc h

  have hmemF : ∀ c ∈ s, baseRen k N m (f c) ∈ W := by
    intro c hc
    rw [← sum_homogeneousComponent (f c), map_sum]
    refine Ideal.sum_mem _ fun d hd => ?_
    have hmem : baseRen k N m (homogeneousComponent d (f c)) * Y ^ c ∈ W := by
      rw [← hcomp c hc d hd]
      exact hH G hG _
    exact (Ideal.IsPrime.mem_or_mem ‹_› hmem).resolve_right
      fun h => hj (Ideal.IsPrime.mem_of_pow_mem ‹_› c h)
  refine Polynomial.ext fun c => ?_
  rw [Polynomial.coeff_zero]
  by_cases hc : c ∈ s
  · have := hf c
    rw [phi_apply, (map_eq_zero_iff W _).2 (hmemF c hc)] at this
    exact Subtype.ext this.symm
  · exact Polynomial.notMem_support_iff.mp hc
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RatioDim
