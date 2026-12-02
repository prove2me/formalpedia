-- Prove2me | solution 1 for Besicovitch.sigma_mul_radius_div_two_le_diam_localAttachmentComponent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:18:54.086438+00:00
-- url     : https://prove2.me/submissions/65fa9a28-2855-4e14-8126-f121d1f490c2

module
public import Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic
public import Definitions.hex_70.hex_8f.Def_Besicovitch_Measure_UniformDensity
public import Definitions.hex_b1.hex_a8.Def_Besicovitch_Rectifiability_CompactAttachmentUnion
public import Definitions.hex_42.hex_ed.Def_Besicovitch_Topology_ConnectedComponent
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Definitions.hex_2e.hex_c8.Def_Besicovitch_Rectifiability_ComponentDiameter
public import Theorems.hex_fd.hex_62.Thm_Besicovitch_BesicovitchPairCondition_mono
public import Theorems.hex_c6.hex_05.Thm_Besicovitch_IsPreconnected_preimage_subtype_of_subset
public import Theorems.hex_ed.hex_cf.Thm_Besicovitch_convex_convexAttachment
public import Theorems.hex_9e.hex_70.Thm_Besicovitch_exists_isClopenWithin_between_connectedComponentIn_closedBall
public import Theorems.hex_85.hex_e3.Thm_Besicovitch_isBounded_of_mem_badConvexSets
public import Theorems.hex_17.hex_5b.Thm_Besicovitch_isCompact_compactAttachmentUnion
public import Theorems.hex_f8.hex_6d.Thm_Besicovitch_mem_badConvexSets
public import Theorems.hex_03.hex_83.Thm_Besicovitch_openConvexHull_mem_badConvexSets
public import Theorems.hex_e4.hex_d0.Thm_Besicovitch_setEDist_empty_left
public import Theorems.hex_28.hex_34.Thm_Besicovitch_setEDist_le_edist_of_mem
public import Theorems.hex_19.hex_6b.Thm_Besicovitch_subset_diameterThickening_of_inter_nonempty
public import Theorems.hex_07.hex_0c.Thm_Besicovitch_subset_openConvexHull
public import Theorems.hex_c6.hex_dc.Thm_Besicovitch_uniformDensitySet_ball_measure_gt
attribute [local simp] Besicovitch.mem_badConvexSets
attribute [local simp] Besicovitch.setEDist_empty_left



set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Besicovitch
theorem _root_.solution [CompleteSpace E]
    [Nontrivial E] [MeasurableSpace E] [OpensMeasurableSpace E] {mu : Measure E}
    {F : Set E} (hF : IsCompact F) {alpha tau sigma gamma : ℝ}
    (halpha : 0 < alpha) (halpha_tau : alpha ≤ tau) (hsigma : 0 ≤ sigma)
    (hsigma_one : sigma < 1) (hsigma_gamma : sigma < gamma) {m : ℕ}
    (huniform : F ⊆ uniformDensitySet mu F gamma m)
    {chosen : Set (Set E)}
    (hchosen : chosen ⊆ badConvexSets mu F alpha)
    (hselect : ∀ V ∈ badConvexSets mu F alpha, ∃ W ∈ chosen,
      (V ∩ W).Nonempty ∧ Metric.diam V < 2 * Metric.diam W)
    (hsum : ∑' V : chosen, Metric.ediam (V : Set E) ≠ ∞)
    {z : E} (hzF : z ∈ F) {rho delta : ℝ} (hrho : 0 < rho)
    (hrho_delta : rho < delta)
    (hannulus : ((Metric.ball z rho \ Metric.ball z (sigma * rho / 2)) ∩ F).Nonempty)
    (hpair : ∀ e₁ e₂ : Set E,
      MeasurableSet e₁ → MeasurableSet e₂ →
      e₁.Nonempty → e₂.Nonempty → 0 < setEDist e₁ e₂ →
      setEDist e₁ e₂ < ENNReal.ofReal delta →
      (∀ x ∈ e₁ ∪ e₂, ∀ r : ℝ, 0 < r → r < 1 / (m + 1 : ℝ) →
        ENNReal.ofReal (2 * sigma * r) < mu (Metric.ball x r)) →
      ∃ v : Set E,
        IsOpen v ∧ (v ∩ e₁).Nonempty ∧ (v ∩ e₂).Nonempty ∧
        ENNReal.ofReal tau * Metric.ediam v < mu (v \ (e₁ ∪ e₂))) :
    sigma * rho / 2 ≤ Metric.diam (localAttachmentComponent F chosen z rho) := by
  let Q := compactAttachmentUnion F chosen
  let C := localAttachmentComponent F chosen z rho
  have hQ : IsCompact Q := isCompact_compactAttachmentUnion hF halpha hchosen hsum
  have hzQ : z ∈ Q := Or.inl hzF
  have hR_nonneg : 0 ≤ sigma * rho / 2 := by positivity
  have hR_rho : sigma * rho / 2 < rho := by nlinarith
  by_contra hdiam
  have hdiam_lt : Metric.diam C < sigma * rho / 2 := lt_of_not_ge hdiam
  have hzK : z ∈ Q ∩ Metric.closedBall z rho :=
    ⟨hzQ, Metric.mem_closedBall_self hrho.le⟩
  have hzC : z ∈ C := mem_connectedComponentIn hzK
  have hC_bounded : IsBounded C :=
    (hQ.inter_right Metric.isClosed_closedBall).isBounded.subset
      (connectedComponentIn_subset _ _)
  have hC_inner : C ⊆ Metric.ball z (sigma * rho / 2) := by
    intro x hxC
    rw [Metric.mem_ball]
    exact (Metric.dist_le_diam_of_mem hC_bounded hxC hzC).trans_lt hdiam_lt
  obtain ⟨H, hCH, hHQ, hH_clopen, hH_compact⟩ :=
    exists_isClopenWithin_between_connectedComponentIn_closedBall hQ hzQ hR_nonneg
      hR_rho hC_inner
  let e₁ := F ∩ H
  let e₂ := F \ H
  have hzH : z ∈ H := hCH hzC
  have he₁_nonempty : e₁.Nonempty := ⟨z, hzF, hzH⟩
  obtain ⟨w, ⟨hw_outer, hw_inner⟩, hwF⟩ := hannulus
  have hwH : w ∉ H := fun hw ↦ hw_inner (hHQ hw).2
  have he₂_nonempty : e₂.Nonempty := ⟨w, hwF, hwH⟩
  have he₁_compact : IsCompact e₁ := hF.inter_right hH_compact.isClosed
  rcases isOpen_induced_iff.mp hH_clopen.isOpen with ⟨O, hO_open, hO_preimage⟩
  have he₂_eq : e₂ = F \ O := by
    ext x
    constructor
    · intro hx
      refine ⟨hx.1, ?_⟩
      intro hxO
      apply hx.2
      have hxQ : x ∈ Q := Or.inl hx.1
      have : (⟨x, hxQ⟩ : Q) ∈ Subtype.val ⁻¹' O := hxO
      have hxHsub : (⟨x, hxQ⟩ : Q) ∈ Subtype.val ⁻¹' H := hO_preimage ▸ this
      exact hxHsub
    · intro hx
      refine ⟨hx.1, ?_⟩
      intro hxH
      have hxQ : x ∈ Q := Or.inl hx.1
      have : (⟨x, hxQ⟩ : Q) ∈ Subtype.val ⁻¹' H := hxH
      have hxOsub : (⟨x, hxQ⟩ : Q) ∈ Subtype.val ⁻¹' O := hO_preimage.symm ▸ this
      have hxO : x ∈ O := hxOsub
      exact hx.2 hxO
  have he₂_compact : IsCompact e₂ := by
    rw [he₂_eq]
    exact hF.diff hO_open
  have he_disjoint : Disjoint e₁ e₂ := by
    rw [disjoint_left]
    intro x hx₁ hx₂
    exact hx₂.2 hx₁.2
  obtain ⟨separation, hseparation_pos, hseparation⟩ :=
    Metric.exists_pos_forall_lt_edist he₁_compact he₂_compact.isClosed he_disjoint
  have hsetEDist_lower : (separation : ℝ≥0∞) ≤ setEDist e₁ e₂ := by
    refine le_iInf fun x ↦ le_iInf fun hx ↦ le_iInf fun y ↦ le_iInf fun hy ↦ ?_
    exact (hseparation x hx y hy).le
  have hsetEDist_pos : 0 < setEDist e₁ e₂ :=
    (ENNReal.coe_pos.mpr hseparation_pos).trans_le hsetEDist_lower
  have hz_e₁ : z ∈ e₁ := ⟨hzF, hzH⟩
  have hw_e₂ : w ∈ e₂ := ⟨hwF, hwH⟩
  have hzw : dist z w < rho := by simpa [dist_comm] using hw_outer
  have hsetEDist_delta : setEDist e₁ e₂ < ENNReal.ofReal delta := by
    calc
      setEDist e₁ e₂ ≤ edist z w := setEDist_le_edist_of_mem hz_e₁ hw_e₂
      _ < ENNReal.ofReal rho := by
        rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hrho]
        exact hzw
      _ < ENNReal.ofReal delta := by
        exact (ENNReal.ofReal_lt_ofReal_iff (hrho.trans hrho_delta)).2 hrho_delta
  have he_partition : e₁ ∪ e₂ = F := by
    ext x
    simp only [e₁, e₂, mem_union, mem_inter_iff, mem_sdiff]
    tauto
  have he₁_measurable : MeasurableSet e₁ := he₁_compact.isClosed.measurableSet
  have he₂_measurable : MeasurableSet e₂ := he₂_compact.isClosed.measurableSet
  have hdensity : ∀ x ∈ e₁ ∪ e₂, ∀ r : ℝ, 0 < r → r < 1 / (m + 1 : ℝ) →
      ENNReal.ofReal (2 * sigma * r) < mu (Metric.ball x r) := by
    intro x hx r hr hrscale
    apply uniformDensitySet_ball_measure_gt hsigma hsigma_gamma
    · exact huniform (he_partition ▸ hx)
    · exact hr
    · exact hrscale
  obtain ⟨U, hU_open, hUe₁, hUe₂, hU_leak⟩ :=
    hpair e₁ e₂ he₁_measurable he₂_measurable he₁_nonempty he₂_nonempty
      hsetEDist_pos hsetEDist_delta hdensity
  have hU_leak_F : ENNReal.ofReal tau * Metric.ediam U < mu (U \ F) := by
    rwa [he_partition] at hU_leak
  have hUF : (U ∩ F).Nonempty := hUe₁.mono <| by
    intro x hx
    exact ⟨hx.1, hx.2.1⟩
  let V := openConvexHull U
  have hV_bad : V ∈ badConvexSets mu F alpha :=
    openConvexHull_mem_badConvexSets halpha_tau hU_open hUF hU_leak_F
  obtain ⟨W, hWchosen, hVW, hdiamVW⟩ := hselect V hV_bad
  have hV_bounded := isBounded_of_mem_badConvexSets halpha hV_bad
  have hV_subset : V ⊆ diameterThickening 2 W :=
    subset_diameterThickening_of_inter_nonempty hV_bounded hVW hdiamVW
  let A := convexAttachment F W
  have hA_subset_Q : A ⊆ Q := by
    intro x hx
    exact Or.inr (mem_iUnion_of_mem ⟨W, hWchosen⟩ hx)
  have hU_subset_V : U ⊆ V := subset_openConvexHull hU_open
  have hUF_subset_A : U ∩ F ⊆ A := by
    intro x hx
    apply subset_closure
    apply subset_convexHull ℝ
    exact ⟨hx.2, hV_subset (hU_subset_V hx.1)⟩
  obtain ⟨x₁, hx₁U, hx₁e₁⟩ := hUe₁
  have hx₁A : x₁ ∈ A := hUF_subset_A ⟨hx₁U, hx₁e₁.1⟩
  have hx₁H : x₁ ∈ H := hx₁e₁.2
  obtain ⟨x₂, hx₂U, hx₂e₂⟩ := hUe₂
  have hx₂A : x₂ ∈ A := hUF_subset_A ⟨hx₂U, hx₂e₂.1⟩
  have hx₂H : x₂ ∉ H := hx₂e₂.2
  have hA_preconnected : IsPreconnected A := (convex_convexAttachment F W).isPreconnected
  have hA_preconnected_Q : IsPreconnected ((↑) ⁻¹' A : Set Q) :=
    Besicovitch.IsPreconnected.preimage_subtype_of_subset hA_preconnected hA_subset_Q
  have hA_meets_H : (((↑) ⁻¹' A : Set Q) ∩ (↑) ⁻¹' H).Nonempty := by
    let xQ : Q := ⟨x₁, hA_subset_Q hx₁A⟩
    exact ⟨xQ, hx₁A, hx₁H⟩
  have hA_subset_H := hA_preconnected_Q.subset_isClopen hH_clopen hA_meets_H
  let x₂Q : Q := ⟨x₂, hA_subset_Q hx₂A⟩
  have hx₂A_Q : x₂Q ∈ ((↑) ⁻¹' A : Set Q) := hx₂A
  exact hx₂H (hA_subset_H hx₂A_Q)
end Besicovitch
