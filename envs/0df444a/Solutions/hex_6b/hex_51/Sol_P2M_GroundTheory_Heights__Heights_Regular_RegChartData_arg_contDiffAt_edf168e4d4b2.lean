-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Regular_RegChartData_arg_contDiffAt_edf168e4d4b2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:51:25.093117+00:00
-- url     : https://prove2.me/submissions/472c4666-c3c6-4929-9526-265610726f26

import Mathlib
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_a0.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_RegMaxReindex
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
import Definitions.hex_ad.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PGlueRegularised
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
open ReciprocityTheory.AnForm.A (IsPsh Mollifier molli coordDiv limsupExt regMax)
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart)
open ReciprocityTheory.AnForm (levi levi_congr levi_comp levi_add_smul levi_re_analytic)
noncomputable section
open GroundTheory.Heights₂.Heights.Regular.RegChartData
variable {D : ℕ} {X : Type*} [TopologicalSpace X] {A : FinHolAtlas D X} (R : RegChartData A)
namespace GroundTheory.Heights₂.Heights.Regular.RegChartData
theorem _root_.solution (ρ : Mollifier D) (η : Fin R.N → X → ℝ) {Cη K t ε : ℝ}
    (hcut : R.IsCutoffFamily η Cη) (ht : 0 < t)
    (hball : ∀ j, ∀ x ∈ closure (R.mid j), closedBall (R.chart j x) t ⊆ (R.chart j).target)
    {ψ : OpenPartialHomeomorph X (Fin D → ℂ)} (hψ : IsCompatChart A ψ) {j : Fin R.N} {x : X}
    (hx : x ∈ ψ.source) (hj : x ∈ R.mid j) :
    ContDiffAt ℝ ∞ (fun y => R.phReg ρ K t j (ψ.symm y) + 4 * ε * η j (ψ.symm y)) (ψ x) := by
  have hxj : x ∈ (R.chart j).source := R.mid_subset_source j hj
  have hT : ContDiffAt ℝ ∞ (R.chart j ∘ ψ.symm) (ψ x) :=
    ((analyticAt_transition hψ (R.compat j) hx hxj).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hTx : (R.chart j ∘ ψ.symm) (ψ x) = R.chart j x := by simp [ψ.left_inv hx]
  have hS := (R.smoothed_local ρ K ht j (hball j x (subset_closure hj))).1
  have hq : ContDiffAt ℝ ∞ (R.q j) (R.chart j x) :=
    (R.q_smooth j).contDiffAt ((R.chart j).open_target.mem_nhds ((R.chart j).map_source hxj))
  rw [← hTx] at hS hq
  have hη := contDiffAt_comp_symm_of_smoothOn hψ (R.isOpen_mid j) (hcut.smooth j) hj hx
  exact ((hS.comp (ψ x) hT).sub (hq.comp (ψ x) hT)).add (contDiffAt_const.mul hη)
end GroundTheory.Heights₂.Heights.Regular.RegChartData
