-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_exists_sum_eq_one_8401bf560e43
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:44:35.989592+00:00
-- url     : https://prove2.me/submissions/75fb3846-d0d8-4d76-ae2b-421ad68ec970

import Mathlib
import Definitions.hex_bb.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideBis
import Definitions.hex_6a.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerExtra
import Definitions.hex_42.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideMore
import Definitions.hex_9a.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideAlt
import Definitions.hex_04.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AevalNeZeroOfMemCellMon
import Theorems.hex_c3.hex_29.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_one_mem_secOver_3ceccf1bf8dd
import Theorems.hex_8d.hex_96.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_prod_zpow_single_d673588af0a6
import Theorems.hex_e7.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_coord_mem_secOver_6a7b924f6b82
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_1a.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_chartSecOver_of_mem_9b1b605d34fa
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver GeneratesOver chartRingOver cellMon)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RowLocCover
variable {F : Type} [Field F] {K : Type} [Fintype K] {ι : K → Type} {Ω : Type} [Field Ω] [Algebra F Ω]
variable [LinearOrder K] [∀ k, Fintype (ι k)] {y : (Σ k, ι k) → Ω} {k₀ : K} {N : ℕ} (e : ι k₀ ≃ Fin (N + 1))
omit [LinearOrder K]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RowLocCover
theorem _root_.solution [DecidableEq K] (hGen : ChartSecGen.Statement) (hMul : ChartSecMul.Statement)
    (hM : IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase F y k₀) (J : Kleiman.Chart (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm)) (k : K) :
    ∃ w : ι k → Ω, (∀ i, w i ∈ chartSecOver F y k₀ e (-Pi.single k 1) J) ∧ ∑ i, w i * y ⟨k, i⟩ = 1 := by
  have h1 : (1 : Ω) ∈ chartSecOver F y k₀ e 0 J := mem_chartSecOver_of_mem F y k₀ e 0 J (one_mem_secOver y)
  have hsub : ∀ δ : K → ℤ, ((Submodule.span (Kleiman.chartRing F (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm) J)
      (chartSecOver F y k₀ e δ J) : Set Ω)) = chartSecOver F y k₀ e δ J := by
    intro δ
    refine Set.Subset.antisymm (fun z hz => ?_) Submodule.subset_span
    have h := hMul F K ι Ω y k₀ N e hM 0 δ J
    rw [zero_add] at h
    rw [← h]
    have hs : chartSecOver F y k₀ e δ J ⊆ chartSecOver F y k₀ e 0 J * chartSecOver F y k₀ e δ J :=
      fun z hz => ⟨1, h1, z, hz, one_mul z⟩
    exact Submodule.span_mono hs hz
  let M' := Submodule.span (Kleiman.chartRing F (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm) J)
    (chartSecOver F y k₀ e (-Pi.single k 1) J)
  let T : Submodule (Kleiman.chartRing F (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm) J) Ω :=
    { carrier := {z | ∃ w : ι k → Ω, (∀ i, w i ∈ M') ∧ ∑ i, w i * y ⟨k, i⟩ = z}
      add_mem' := by
        rintro _ _ ⟨w, hw, rfl⟩ ⟨w', hw', rfl⟩
        exact ⟨w + w', fun i => M'.add_mem (hw i) (hw' i), by simp [add_mul, Finset.sum_add_distrib]⟩
      zero_mem' := ⟨0, fun _ => M'.zero_mem, by simp⟩
      smul_mem' := by
        rintro r _ ⟨w, hw, rfl⟩
        exact ⟨r • w, fun i => M'.smul_mem r (hw i), by simp [Finset.smul_sum]⟩ }
  let σ := Fintype.equivFin (ι k)
  have hgen : GeneratesOver F y (Pi.single k 1) (fun j => y ⟨k, σ.symm j⟩) := by
    intro c hc
    refine ⟨fun j => if j = σ (c k) then 1 else 0, fun j => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact Subalgebra.one_mem _
      · exact Subalgebra.zero_mem _
    · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        Equiv.symm_apply_apply]
      rw [prod_zpow_single k (fun k' => y ⟨k', c k'⟩)]
      exact mul_inv_cancel₀ (hc k)
  have hspan := (hGen F K ι Ω y k₀ N e hM (Pi.single k 1) _ (fun j => y ⟨k, σ.symm j⟩)
    (fun j => coord_mem_secOver y k _)).mp hgen J
  have hone : (1 : Ω) ∈ Submodule.span (Kleiman.chartRing F (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm) J)
      (chartSecOver F y k₀ e (-Pi.single k 1) J * chartSecOver F y k₀ e (Pi.single k 1) J) := by
    have h := hMul F K ι Ω y k₀ N e hM (-Pi.single k 1) (Pi.single k 1) J
    rw [neg_add_cancel] at h
    rw [← SetLike.mem_coe, h]
    exact h1
  have hle : Submodule.span (Kleiman.chartRing F (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm) J)
      (chartSecOver F y k₀ e (-Pi.single k 1) J * chartSecOver F y k₀ e (Pi.single k 1) J) ≤ T := by
    rw [Submodule.span_le]
    rintro _ ⟨p, hp, q, hq, rfl⟩
    rw [← hspan, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at hq
    obtain ⟨c, rfl⟩ := hq
    refine ⟨fun i => c (σ i) • p, fun i => M'.smul_mem _ (Submodule.subset_span hp), ?_⟩
    calc ∑ i, (c (σ i) • p) * y ⟨k, i⟩ = ∑ i, p * (c (σ i) • y ⟨k, σ.symm (σ i)⟩) :=
          Finset.sum_congr rfl fun i _ => by simp only [Equiv.symm_apply_apply, smul_mul_assoc, mul_smul_comm]
      _ = ∑ j, p * (c j • y ⟨k, σ.symm j⟩) := Equiv.sum_comp σ (fun j => p * (c j • y ⟨k, σ.symm j⟩))
      _ = p * ∑ j, c j • y ⟨k, σ.symm j⟩ := (Finset.mul_sum _ _ _).symm
  obtain ⟨w, hw, hsum⟩ := hle hone
  exact ⟨w, fun i => by rw [← hsub]; exact hw i, hsum⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RowLocCover
