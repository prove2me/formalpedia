-- Prove2me | solution 1 for GlobalTheory.ChernCompare.formAt_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:37:57.537395+00:00
-- url     : https://prove2.me/submissions/bb622cdd-26a0-4d97-88e7-91ad43020317

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_5f.hex_80.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffMulOfTsupport
import Definitions.hex_03.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormBoundedByPositivePotential
import Theorems.hex_47.hex_b9.Thm_GlobalTheory_ChernCompare_compat_self
import Theorems.hex_9f.hex_fa.Thm_GlobalTheory_ChernCompare_pot_contDiffAt
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.ChernCompare
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.ChernCompare
theorem _root_.solution {A : FinHolAtlas e X} (P : LocPot X) (hP : IsPotential A P)
    {ψ : OpenPartialHomeomorph X (Fin e → ℂ)} (hψ : IsCompatChart A ψ) (j : Fin A.n)
    {z : Fin e → ℂ} (hz : z ∈ ψ.target) (hj : ψ.symm z ∈ (A.chart j).source) (w : Fin e → ℂ) :
    formAt ψ P z w = formAt (A.chart j) P (A.chart j (ψ.symm z))
      (fderiv ℂ (A.chart j ∘ ψ.symm) z w) := by
  have hT : AnalyticAt ℂ (A.chart j ∘ ψ.symm) z := (hψ j).2 z ⟨hz, hj⟩
  have hl : (A.chart j).symm (A.chart j (ψ.symm z)) = ψ.symm z := (A.chart j).left_inv hj
  have hφ : ContDiffAt ℝ 2 (P.φ (ψ.symm z) ∘ (A.chart j).symm) ((A.chart j ∘ ψ.symm) z) := by
    refine pot_contDiffAt hP (compat_self A j) _ ((A.chart j).map_source hj) ?_
    simp only [Function.comp_apply]
    rw [hl]
    exact P.mem_U _
  have hev : (P.φ (ψ.symm z) ∘ ψ.symm) =ᶠ[𝓝 z]
      ((P.φ (ψ.symm z) ∘ (A.chart j).symm) ∘ (A.chart j ∘ ψ.symm)) := by
    filter_upwards [(ψ.isOpen_inter_preimage_symm (A.chart j).open_source).mem_nhds ⟨hz, hj⟩]
      with u hu
    simp [(A.chart j).left_inv hu.2]
  unfold formAt
  rw [hl, levi_congr hev, levi_comp w hT hφ]
  rfl
end GlobalTheory.ChernCompare
