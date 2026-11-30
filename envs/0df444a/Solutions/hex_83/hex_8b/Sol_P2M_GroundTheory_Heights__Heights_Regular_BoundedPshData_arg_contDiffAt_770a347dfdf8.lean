-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Regular_BoundedPshData_arg_contDiffAt_770a347dfdf8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:47:34.80263+00:00
-- url     : https://prove2.me/submissions/acfa77c4-6297-4fd6-990d-20708d0d54c0

import Mathlib
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_a0.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_RegMaxReindex
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_14.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PBoundedGlue
import Theorems.hex_e1.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedPshData_smoothed_local_1729999991af
import Theorems.hex_81.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Regular_PotentialCharts_mid_subset_source_96b409876f03
import Theorems.hex_4b.hex_16.Thm_P2M_GroundTheory_Heights__Heights_Regular_RegChartData_smoothed_local_a8630248a862
import Theorems.hex_58.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_Regular_analyticAt_transition_63e9fc06e079
import Theorems.hex_f4.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_Regular_contDiffAt_comp_symm_of_smoothOn_ea30a6a65011
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Regular
open Metric Filter Topology Set
open scoped ContDiff
open ReciprocityTheory.AnForm.A (IsPsh Mollifier molli regMax shrink)
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart)
open ReciprocityTheory.AnForm (levi levi_congr levi_comp levi_add_smul levi_re_analytic)
noncomputable section
open GroundTheory.Heights₂.Heights.Regular.BoundedPshData
variable {D : ℕ} {X : Type*} [TopologicalSpace X] {A : FinHolAtlas D X} (B : BoundedPshData A)
namespace GroundTheory.Heights₂.Heights.Regular.BoundedPshData
theorem _root_.solution (ρ : Mollifier D) (η : Fin B.N → X → ℝ) {Cη t ε : ℝ}
    (hcut : B.IsCutoffFamily η Cη) (ht : 0 < t)
    (hball : ∀ j, ∀ x ∈ closure (B.mid j), closedBall (B.chart j x) t ⊆ (B.chart j).target)
    {ψ : OpenPartialHomeomorph X (Fin D → ℂ)} (hψ : IsCompatChart A ψ) {j : Fin B.N} {x : X}
    (hx : x ∈ ψ.source) (hj : x ∈ B.mid j) :
    ContDiffAt ℝ ∞ (fun y => B.phReg ρ t j (ψ.symm y) + 4 * ε * η j (ψ.symm y)) (ψ x) := by
  have hxj : x ∈ (B.chart j).source := B.mid_subset_source j hj
  have hT : ContDiffAt ℝ ∞ (B.chart j ∘ ψ.symm) (ψ x) :=
    ((analyticAt_transition hψ (B.compat j) hx hxj).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hTx : (B.chart j ∘ ψ.symm) (ψ x) = B.chart j x := by simp [ψ.left_inv hx]
  have hS := (B.smoothed_local ρ ht j (hball j x (subset_closure hj))).1
  have hq : ContDiffAt ℝ ∞ (B.q j) (B.chart j x) :=
    (B.q_smooth j).contDiffAt ((B.chart j).open_target.mem_nhds ((B.chart j).map_source hxj))
  rw [← hTx] at hS hq
  have hη := contDiffAt_comp_symm_of_smoothOn hψ (B.isOpen_mid j) (hcut.smooth j) hj hx
  exact ((hS.comp (ψ x) hT).sub (hq.comp (ψ x) hT)).add (contDiffAt_const.mul hη)
end GroundTheory.Heights₂.Heights.Regular.BoundedPshData
