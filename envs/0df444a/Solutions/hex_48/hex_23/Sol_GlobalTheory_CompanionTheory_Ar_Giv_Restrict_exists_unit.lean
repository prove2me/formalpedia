-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.Restrict.exists_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:28:22.781006+00:00
-- url     : https://prove2.me/submissions/e0834d4b-9ef7-4e43-8b19-aa463dede2fc

import Mathlib
import Definitions.hex_ba.hex_eb.Def_ReciprocityTheory_AnalyticForms_LeviForms_UnifInt
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_5f.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PHyperplaneDivisible
import Definitions.hex_1d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformRestrictionStatementHolds
import Theorems.hex_24.hex_16.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Restrict_holoOn_continuousOn
import Theorems.hex_f7.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Restrict_holoOn_of_chart
import Theorems.hex_8f.hex_bb.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Restrict_subset_closure_ne
import Theorems.hex_4a.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Restrict_exists_quot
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
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.Restrict
noncomputable section
open ReciprocityTheory.AnForm.M.SimpleNormalCrossingSliceCharts Set
variable {X : Type} [TopologicalSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv.Restrict
theorem _root_.solution {e : ℕ} (A : FinHolAtlas e X) {ψ φ : OpenPartialHomeomorph X (Fin e → ℂ)}
    (hψ : IsCompatChart A ψ) (hφ : IsCompatChart A φ) {i j : Fin e}
    (h0 : ∀ y ∈ ψ.source ∩ φ.source, ψ y i = 0 ↔ φ y j = 0) :
    ∃ h : X → ℂ, A.HoloOn (ψ.source ∩ φ.source) h ∧ (∀ y ∈ ψ.source ∩ φ.source, h y ≠ 0) ∧
      ∀ y ∈ ψ.source ∩ φ.source, φ y j = h y * ψ y i := by
  obtain ⟨G₁, hG₁, e₁⟩ := exists_quot A hψ hφ (i := i) (j := j) (fun y hy => (h0 y hy).1)
  obtain ⟨G₂, hG₂, e₂⟩ := exists_quot A hφ hψ (i := j) (j := i)
    (fun y hy => (h0 y ⟨hy.2, hy.1⟩).2)
  have hSo : IsOpen (ψ.source ∩ φ.source) := ψ.open_source.inter φ.open_source
  have H₁ : A.HoloOn (ψ.source ∩ φ.source) (fun y => G₁ (ψ y)) :=
    holoOn_of_chart A hψ inter_subset_left hG₁
  have H₂ : A.HoloOn (ψ.source ∩ φ.source) (fun y => G₂ (φ y)) :=
    holoOn_of_chart A hφ inter_subset_right (fun y hy => hG₂ y ⟨hy.2, hy.1⟩)
  have key : EqOn (fun y => G₁ (ψ y) * G₂ (φ y)) (fun _ => (1 : ℂ)) (ψ.source ∩ φ.source) := by
    refine Set.EqOn.of_subset_closure (s := {y ∈ ψ.source ∩ φ.source | ψ y i ≠ 0}) ?_
      ((holoOn_continuousOn A H₁ hSo).mul (holoOn_continuousOn A H₂ hSo)) continuousOn_const
      (fun y hy => hy.1) (subset_closure_ne ψ i hSo inter_subset_left)
    rintro y ⟨hy, hne⟩
    have a₁ := e₁ y hy
    have a₂ := e₂ y ⟨hy.2, hy.1⟩
    rw [a₁] at a₂
    have : ψ y i * (G₁ (ψ y) * G₂ (φ y)) = ψ y i * 1 := by rw [mul_one, ← mul_assoc, ← a₂]
    exact mul_left_cancel₀ hne this
  refine ⟨fun y => G₁ (ψ y), H₁, fun y hy h => ?_, fun y hy => ?_⟩
  · have := key hy
    simp [h] at this
  · rw [e₁ y hy, mul_comm]
end GlobalTheory.CompanionTheory.Ar.Giv.Restrict
