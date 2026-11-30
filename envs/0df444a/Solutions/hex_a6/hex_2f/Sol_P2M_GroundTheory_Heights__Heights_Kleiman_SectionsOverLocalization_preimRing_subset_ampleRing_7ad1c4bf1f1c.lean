-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_preimRing_subset_ampleRing_7ad1c4bf1f1c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:38:12.161416+00:00
-- url     : https://prove2.me/submissions/02180aac-02d9-45ad-9839-e79c4b7c395b

import Mathlib
import Definitions.hex_ce.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ObjectsAlt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_ae.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AmpleRingFiniteSt
import Definitions.hex_03.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsAmpleByFiniteMapOfFinite
import Theorems.hex_8f.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_pow_sub_iff_graph_3c139aa34853
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_6e.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_div_mem_graphRing_inl_bef37aab1a06
import Theorems.hex_85.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_div_mem_graphRing_inr_c9ec6578aa00
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_99.hex_11.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_secs_iff_f187cd14b5e6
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N m : ℕ} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (Q : Kleiman.LineBundle S x) (n : ℤ) (s : Fin m → Ω)
    (hgen : IsGraphGen Q n s) (D : Kleiman.AmpleData S x Q) {j : Fin (D.r + 1)} (hj : D.h j ≠ 0) :
    (IndefiniteRowSideFullHecke.Kleiman2.preimRing S (graphVec x s) D.h j : Set Ω) ⊆
      Kleiman.ampleRing Q.toSubSystem D.m (D.h j) := by
  intro f hf
  have hf0 : f ∈ IndefiniteRowSideFullHecke.Kleiman2.preimRing S (graphVec x s) D.h j := hf
  simp only [IndefiniteRowSideFullHecke.Kleiman2.preimRing, Algebra.mem_iInf] at hf0
  rw [Kleiman.ampleRing, Set.mem_iInter]
  intro I
  obtain ⟨i, hiI⟩ := I.2.1
  have hi : x i ≠ 0 := (Kleiman.mem_support x).mp (I.2.2 hiI)
  suffices h : ∃ M : ℕ, f * D.h j ^ M ∈ (Q.pow (D.m * M)).sub (Kleiman.singleChart hi) by
    obtain ⟨M, hM⟩ := h
    exact ⟨M, (Q.pow (D.m * M)).mono _ I (Finset.singleton_subset_iff.mpr hiI) _ hM⟩
  have hsec : ∀ l, D.h l ∈ (Q.pow D.m).sub (Kleiman.singleChart hi) := fun l =>
    (mem_secs_iff _ _).mp (D.mem_secs l) i hi
  have hM : ∀ j', ∃ M : ℕ, s j' ≠ 0 →
      (D.h j * (x i ^ n * (s j')⁻¹) ^ D.m) ^ M * f ∈ graphRing S x s i j' := by
    intro j'
    by_cases hj' : s j' = 0
    · exact ⟨0, fun h => absurd hj' h⟩
    have he : D.h j * (x i ^ n * (s j')⁻¹) ^ D.m ∈ graphRing S x s i j' :=
      (mem_pow_sub_iff_graph Q n s hgen hi D.m _).mp (hsec j) j' hj'
    have hle : chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.joinVec (graphVec x s) (IndefiniteRowSideFullHecke.Kleiman2.oneBlock D.h))
        (IndefiniteRowSideFullHecke.Kleiman2.joinChart (graphChart i j') fun _ => j) ≤ powMulMem (graphRing S x s i j') _ he := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨⟨(⟨⟩ | ⟨⟩) | ⟨⟩, a⟩, rfl⟩
      · exact ⟨0, by rw [pow_zero, one_mul]; exact div_mem_graphRing_inl x s i a j'⟩
      · exact ⟨0, by rw [pow_zero, one_mul]; exact div_mem_graphRing_inr x s i j' a⟩
      · refine ⟨1, ?_⟩
        have h1 := (mem_pow_sub_iff_graph Q n s hgen hi D.m _).mp (hsec a) j' hj'
        change (D.h j * (x i ^ n * (s j')⁻¹) ^ D.m) ^ 1 * (D.h a / D.h j) ∈ _
        have : (D.h j * (x i ^ n * (s j')⁻¹) ^ D.m) ^ 1 * (D.h a / D.h j) =
            D.h a * (x i ^ n * (s j')⁻¹) ^ D.m := by
          field_simp
        rw [this]
        exact h1
    obtain ⟨M, hM⟩ := hle (hf0 (graphChart i j') (by rintro (⟨⟩ | ⟨⟩); exacts [hi, hj']))
    exact ⟨M, fun _ => hM⟩
  choose M hM using hM
  refine ⟨∑ j', M j', (mem_pow_sub_iff_graph Q n s hgen hi _ _).mpr fun j' hj' => ?_⟩
  have he : D.h j * (x i ^ n * (s j')⁻¹) ^ D.m ∈ graphRing S x s i j' :=
    (mem_pow_sub_iff_graph Q n s hgen hi D.m _).mp (hsec j) j' hj'
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j') : M j' ≤ ∑ j', M j')
  rw [hd]
  have : f * D.h j ^ (M j' + d) * (x i ^ n * (s j')⁻¹) ^ (D.m * (M j' + d)) =
      (D.h j * (x i ^ n * (s j')⁻¹) ^ D.m) ^ d * ((D.h j * (x i ^ n * (s j')⁻¹) ^ D.m) ^ M j' * f) := by
    ring
  rw [this]
  exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ he _) (hM j' hj')
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
