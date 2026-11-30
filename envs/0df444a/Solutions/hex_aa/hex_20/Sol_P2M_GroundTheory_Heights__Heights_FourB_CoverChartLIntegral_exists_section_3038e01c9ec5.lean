-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FourB_CoverChartLIntegral_exists_section_3038e01c9ec5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:41:59.227848+00:00
-- url     : https://prove2.me/submissions/8cf2c994-73cf-471a-86c9-7a2692d02513

import Mathlib
import Definitions.hex_18.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsCoverInt
import Definitions.hex_df.hex_79.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Degree
import Definitions.hex_c9.hex_6f.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveA
import Definitions.hex_4e.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PCoverChartLIntegral
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB
open ReciprocityTheory.AnForm.M MeasureTheory Topology
noncomputable section
open GroundTheory.Heights₂.Heights.FourB.CoverChartLIntegral
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.FourB.CoverChartLIntegral
theorem _root_.solution [Nonempty X] {q : X → Fin e → ℂ} {W : Set X} {U : Set (Fin e → ℂ)}
    (hopen : ∀ O : Set X, IsOpen O → O ⊆ W → IsOpen (q '' O)) (hW : IsOpen W)
    (hbij : Set.BijOn q W U) :
    ∃ s : (Fin e → ℂ) → X, ContinuousOn s U ∧ (∀ u ∈ U, s u ∈ W ∧ q (s u) = u) ∧
      ∀ x ∈ W, s (q x) = x := by
  refine ⟨Function.invFunOn q W, ?_, fun u hu => Function.invFunOn_pos (hbij.surjOn hu),
    fun x hx => hbij.injOn.leftInvOn_invFunOn hx⟩
  rw [continuousOn_iff']
  intro t ht
  refine ⟨q '' (W ∩ t), hopen _ (hW.inter ht) Set.inter_subset_left, ?_⟩
  ext u
  simp only [Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨hut, hu⟩
    have h := Function.invFunOn_pos (hbij.surjOn hu)
    exact ⟨⟨_, ⟨h.1, hut⟩, h.2⟩, hu⟩
  · rintro ⟨⟨x, ⟨hxW, hxt⟩, rfl⟩, hu⟩
    refine ⟨?_, hu⟩
    show Function.invFunOn q W (q x) ∈ t
    rw [hbij.injOn.leftInvOn_invFunOn hxW]
    exact hxt
end GroundTheory.Heights₂.Heights.FourB.CoverChartLIntegral
