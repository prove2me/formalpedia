-- Prove2me | solution 1 for GlobalTheory.ChartPsh.local_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:11:27.072832+00:00
-- url     : https://prove2.me/submissions/b39e7a5e-e71b-4e07-bdf4-f0a4aab0fba4

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_76.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartPotentialContinuousOn
import Theorems.hex_c4.hex_f5.Thm_GlobalTheory_HermFrame_OneFormBound_mono
import Theorems.hex_8d.hex_8c.Thm_GlobalTheory_HermFrame_TwoFormBound_mono
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_ba.hex_5d.Thm_GlobalTheory_IsPshC2On_add
import Theorems.hex_18.hex_a9.Thm_GlobalTheory_IsPshC2On_mono
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.ChartPsh
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic
variable {D : ℕ} {Y : Type} [TopologicalSpace Y]
namespace GlobalTheory.ChartPsh
theorem _root_.solution (A : FinHolAtlas D Y) (Θ : LocPot Y) (u : Y → ℝ) (S : Set Y) (x : Y)
    (Φ : OpenPartialHomeomorph Y (Fin D → ℂ)) (hS : IsOpen S) (hΘ : IsPotential A Θ)
    (hu : A.SmoothOn S u) (hN : SumNonnegOn A Θ u S) (hΦ : IsCompatChart A Φ)
    {w₀ : Fin D → ℂ} (hw : w₀ ∈ Φ.target ∩ Φ.symm ⁻¹' (Θ.U x ∩ S)) :
    ContDiffAt ℝ 2 (fun w => 2 * Θ.φ x (Φ.symm w) + u (Φ.symm w)) w₀ ∧
      ∀ v, 0 ≤ levi (fun w => 2 * Θ.φ x (Φ.symm w) + u (Φ.symm w)) w₀ v := by
  have hyΦ : Φ.symm w₀ ∈ Φ.source := Φ.map_target hw.1
  obtain ⟨j, hj⟩ := A.cover (Φ.symm w₀)
  let F : (Fin D → ℂ) → ℝ := fun z => 2 * Θ.φ x ((A.chart j).symm z) + u ((A.chart j).symm z)
  let τ : (Fin D → ℂ) → (Fin D → ℂ) := A.chart j ∘ Φ.symm
  have hτa : AnalyticAt ℂ τ w₀ := (hΦ j).2 w₀ ⟨hw.1, hj⟩
  have hP : IsOpen ((A.chart j).target ∩ (A.chart j).symm ⁻¹' (Θ.U x ∩ S)) :=
    (A.chart j).isOpen_inter_preimage_symm ((Θ.isOpen_U x).inter hS)
  have hFs : ContDiffOn ℝ ∞ F ((A.chart j).target ∩ (A.chart j).symm ⁻¹' (Θ.U x ∩ S)) := by
    have h1 := (hΘ.1 x j).mono (fun z hz => ⟨hz.1, hz.2.1⟩ :
      (A.chart j).target ∩ (A.chart j).symm ⁻¹' (Θ.U x ∩ S) ⊆
        (A.chart j).target ∩ (A.chart j).symm ⁻¹' Θ.U x)
    have h2 := (hu j).mono (fun z hz => ⟨hz.1, hz.2.2⟩ :
      (A.chart j).target ∩ (A.chart j).symm ⁻¹' (Θ.U x ∩ S) ⊆
        (A.chart j).target ∩ (A.chart j).symm ⁻¹' S)
    exact (contDiffOn_const.mul h1).add h2
  have hτw : τ w₀ ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' (Θ.U x ∩ S) := by
    refine ⟨(A.chart j).map_source hj, ?_⟩
    show (A.chart j).symm (A.chart j (Φ.symm w₀)) ∈ Θ.U x ∩ S
    rw [(A.chart j).left_inv hj]
    exact hw.2
  have hFa : ContDiffAt ℝ 2 F (τ w₀) :=
    (hFs.contDiffAt (hP.mem_nhds hτw)).of_le (WithTop.coe_le_coe.2 le_top)
  have hev : (fun w => 2 * Θ.φ x (Φ.symm w) + u (Φ.symm w)) =ᶠ[𝓝 w₀] F ∘ τ := by
    have h := (Φ.continuousAt_symm hw.1).preimage_mem_nhds ((A.chart j).open_source.mem_nhds hj)
    filter_upwards [h] with w hw'
    simp only [F, τ, Function.comp_apply, (A.chart j).left_inv hw']
  refine ⟨(hFa.comp w₀ hτa.restrictScalars.contDiffAt).congr_of_eventuallyEq hev, fun v => ?_⟩
  rw [levi_congr hev, levi_comp v hτa hFa]
  exact hN x j (τ w₀) hτw _
end GlobalTheory.ChartPsh
