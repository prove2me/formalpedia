-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.Restrict.exists_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:14:20.816534+00:00
-- url     : https://prove2.me/submissions/dffb27c9-0682-4bfc-99e3-fbe2ff6c1f76

import Mathlib
import Definitions.hex_ba.hex_eb.Def_ReciprocityTheory_AnalyticForms_LeviForms_UnifInt
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_5f.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PHyperplaneDivisible
import Definitions.hex_1d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformRestrictionStatementHolds
import Theorems.hex_05.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ConvergenceRate_proof_cb615c5b80b4
import Theorems.hex_fc.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ConvergenceSigned_proof_f96141aa57a0
import Theorems.hex_33.hex_37.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_EnergySum_proof_8c8ac0b7b261
import Theorems.hex_2e.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_HyperplaneDivisible_proof_ecafc15bc32a
import Theorems.hex_6a.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TelescopingFamily_proof_620a6ef5de6f
import Theorems.hex_f9.hex_29.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_Telescoping_proof_3d108e34d8f5
import Theorems.hex_b8.hex_18.Thm_ReciprocityTheory_AnForm_M_SimpleNormalCrossingSliceCharts_compat_trans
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
    (h0 : ∀ y ∈ ψ.source ∩ φ.source, ψ y i = 0 → φ y j = 0) :
    ∃ G : (Fin e → ℂ) → ℂ, (∀ y ∈ ψ.source ∩ φ.source, AnalyticAt ℂ G (ψ y)) ∧
      ∀ y ∈ ψ.source ∩ φ.source, φ y j = ψ y i * G (ψ y) := by
  have hΩ : IsOpen (ψ.target ∩ ψ.symm ⁻¹' φ.source) := ψ.isOpen_inter_preimage_symm φ.open_source
  have hF : AnalyticOnNhd ℂ (fun z => φ (ψ.symm z) j) (ψ.target ∩ ψ.symm ⁻¹' φ.source) :=
    fun z hz => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin e => ℂ) j).analyticAt _).comp
      (compat_trans A hψ hφ hz.1 hz.2)
  have hmem : ∀ y ∈ ψ.source ∩ φ.source, ψ y ∈ ψ.target ∩ ψ.symm ⁻¹' φ.source := fun y hy =>
    ⟨ψ.map_source hy.1, by
      show ψ.symm (ψ y) ∈ φ.source
      rw [ψ.left_inv hy.1]; exact hy.2⟩
  obtain ⟨G, hG, hGe⟩ := GroundTheory.Heights₂.Heights.AnalyticLimit.HyperplaneDivisible.proof e _ _ i hΩ hF
    (fun z hz hzi => h0 _ ⟨ψ.map_target hz.1, hz.2⟩ (by rw [ψ.right_inv hz.1]; exact hzi))
  refine ⟨G, fun y hy => hG _ (hmem y hy), fun y hy => ?_⟩
  have := hGe _ (hmem y hy)
  simpa [ψ.left_inv hy.1] using this
end GlobalTheory.CompanionTheory.Ar.Giv.Restrict
