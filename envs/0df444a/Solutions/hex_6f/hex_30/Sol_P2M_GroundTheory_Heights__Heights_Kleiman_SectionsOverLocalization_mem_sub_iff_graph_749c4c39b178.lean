-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_sub_iff_graph_749c4c39b178
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:47:38.124884+00:00
-- url     : https://prove2.me/submissions/55c05a6b-716b-4d4d-94ee-0896a91b8fc9

import Mathlib
import Definitions.hex_2e.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AlgebraMapMemChartRingLine
import Definitions.hex_4d.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_EqZeroOrIsHomogeneousOfMemPolyPiece
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_bf.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsGraphGenTwistBundleZero
import Theorems.hex_cc.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_span_of_div_mem_c2c12c00d66a
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_85.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_div_mem_graphRing_inr_c9ec6578aa00
import Theorems.hex_4d.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRing_le_graphRing_c35bfa382e4a
import Theorems.hex_aa.hex_33.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphRing_le_30817d1e8ae3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_a7.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_mem_twist_twistSys_iff_89a1717ba8b8
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b


attribute [local simp] GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.graphVec_inl
attribute [local simp] GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.graphVec_inr
attribute [local simp] GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.graphChart_inl
attribute [local simp] GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.graphChart_inr
attribute [local simp] GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.graphDeg_inl
attribute [local simp] GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.graphDeg_inr

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N m : ℕ} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (Q : Kleiman.LineBundle S x) (n : ℤ) (s : Fin m → Ω)
    (hgen : IsGraphGen Q n s)
    {i : Fin (N + 1)} (hi : x i ≠ 0) (t : Ω) :
    t ∈ Q.sub (Kleiman.singleChart hi) ↔
      ∀ j, s j ≠ 0 → t * (x i ^ n * (s j)⁻¹) ∈ graphRing S x s i j := by
  set I := Kleiman.singleChart hi with hIdef
  have hiI : i ∈ I.1 := Finset.mem_singleton_self i
  have hxn : x i ^ n ≠ 0 := zpow_ne_zero n hi
  let g : Fin m → Ω := fun b => x i ^ (-n) * s b
  have hgQ : Submodule.span (Kleiman.chartRing S x I) (Set.range g) = Q.sub I := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      have hb : s b ∈ (Q.twist (Kleiman.twistSys S x n)).sub I := by
        rw [← hgen I]; exact Submodule.subset_span ⟨b, rfl⟩
      obtain ⟨y, hy, hyb⟩ := (TranslateEq.mem_twist_twistSys_iff Q.toSubSystem n I hiI (s b)).mp hb
      have : g b = y := by
        simp only [g, hyb, smul_eq_mul, zpow_neg]
        field_simp
      rw [SetLike.mem_coe, this]
      exact hy
    · intro y hy
      have hy' : x i ^ n * y ∈ Submodule.span (Kleiman.chartRing S x I) (Set.range s) := by
        rw [hgen I]
        exact (TranslateEq.mem_twist_twistSys_iff Q.toSubSystem n I hiI _).mpr ⟨y, hy, rfl⟩
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hy'
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨a, ?_⟩
      simp only [g, Subalgebra.smul_def, smul_eq_mul] at ha ⊢
      have : ∑ b, (a b : Ω) * (x i ^ (-n) * s b) = x i ^ (-n) * ∑ b, (a b : Ω) * s b := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      rw [this, ha, zpow_neg]
      field_simp
  have hgdiv : ∀ b j, g b / g j = s b / s j := by
    intro b j
    simp only [g, zpow_neg]
    field_simp
  have hgt : ∀ j, t / g j = t * (x i ^ n * (s j)⁻¹) := by
    intro j
    simp only [g, zpow_neg]
    field_simp
  rw [← hgQ]
  constructor
  · intro ht j _
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp ht
    rw [← hgt, Finset.sum_div]
    refine Subalgebra.sum_mem _ fun b _ => ?_
    rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc, hgdiv]
    exact Subalgebra.mul_mem _ (chartRing_le_graphRing x s hi j (a b).2) (div_mem_graphRing_inr x s i j b)
  · intro ht
    obtain ⟨Q', hQ'⟩ := Q.invertible I
    rw [← hgQ] at hQ'
    refine mem_span_of_div_mem _ Q' g hQ' (fun j => graphRing S x s i j) ?_ t ?_
    · intro j _
      refine graphRing_le x s hi j _ (fun a ha => Algebra.subset_adjoin (Or.inl ha)) fun b => ?_
      rw [← hgdiv]
      exact Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)
    · intro j hj
      have hsj : s j ≠ 0 := by
        intro h0; apply hj; simp [g, h0]
      rw [hgt]
      exact ht j hsj
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
