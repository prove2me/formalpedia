-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ChartMetric_equiv_3d2aac2c9bcd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:15:02.930416+00:00
-- url     : https://prove2.me/submissions/9b0d0f2f-680e-4324-aa28-b19b2af4e990

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_37.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_AddBlockEquivSymmChartRingMap
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
import Definitions.hex_ad.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_EvalConeConj
import Theorems.hex_07.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_hPlus_conj_eab051a74468
import Theorems.hex_59.hex_02.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockEq_addBlockEquiv_symm_conePoints_cdac442ac8de
import Theorems.hex_ae.hex_10.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockEq_extPoints_eq_17e27f278a8b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
namespace ChartMetric
theorem _root_.solution :
    GroundTheory.Heights₂.Heights.ChartMetric.Statement ↔ GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.ChartMetric.Statement := by
  constructor
  · intro hA ι _ _ n P D G Γ N hN
    obtain ⟨⟨H, hdeg, hmet, -⟩, hpts⟩ :=
      hA ι n P (toObjects D) N hN G.d G.g G.isFormSystem Γ.r Γ.f Γ.δ Γ.isHomogGenerators
    have hmet' : ∀ w : Cone D.dims ℂ, BlockNonzero w → H.metric w = hPlus G Γ N w := hmet
    refine ⟨⟨⟨H.deg, hPlus G Γ N, ?_, ?_, ?_⟩, hdeg, rfl⟩, ?_⟩
    · intro w hw
      rw [← hmet' w hw]
      exact H.metric_pos w hw
    · intro c w hc hw
      have hw' : BlockNonzero (fun k i ↦ c k * w k i) := by
        intro k hk
        apply hw k
        funext i
        have := congrFun hk i
        simpa [hc k] using this
      rw [← hmet' _ hw', ← hmet' _ hw]
      exact H.metric_smul c w hc hw
    · exact H.metric_smooth.congr fun w hw ↦ (hmet' w hw).symm
    intro w hw la c hc hj
    have hw' : w ∈ (toObjects D).extPoints := by
      have e : (toObjects D).extPoints = conePoints D.ext ℂ := AddBlockEq.addBlockEquiv_symm_conePoints D
      rw [e]
      exact hw
    exact hpts w hw' c la hc hj
  · intro hB ι _ _ n P D N hN d g hg r f δ hf
    obtain ⟨⟨A, hdeg, hmet⟩, hpts⟩ :=
      hB ι n P (ofObjects D) (ChartForms.ofFormSystem hg) (GenSystem.ofIsHomogGenerators hf) N hN
    refine ⟨⟨A, hdeg, fun w _ ↦ congrFun hmet w, fun hN' w hw ↦ ?_⟩, ?_⟩
    · exact (congrFun hmet _).trans ((hPlus_conj (ChartForms.ofFormSystem hg) (GenSystem.ofIsHomogGenerators hf) N hN' w hw).trans (congrFun hmet w).symm)
    · intro w hw c la hc hj
      have hw' : w ∈ conePoints (ofObjects D).ext ℂ := by
        have e : D.extPoints = conePoints (AddBlockEq.toIndefiniteRowSideFullHecke D).ext ℂ := AddBlockEq.extPoints_eq D
        rw [e] at hw
        exact hw
      exact hpts w hw' la c hc hj
end ChartMetric
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
