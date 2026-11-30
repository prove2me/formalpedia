-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListTailLogSmooth_proof_fb4ea2d2fb1f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:50:10.797061+00:00
-- url     : https://prove2.me/submissions/ee321f75-e5e5-42d5-b6a2-9c7f8d494bb9

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_bc.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListTailLog
import Definitions.hex_b8.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListTailLogSmooth
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
import Definitions.hex_95.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PListTailLogSmooth
import Theorems.hex_6a.hex_88.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_regChartData_continuousOn_r_dd95a88779f0
import Theorems.hex_2a.hex_97.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_tailLogBound_of_le_af519714a6f5
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable)
open ReciprocityTheory.AnForm.A (coordDiv)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace ListTailLogSmooth
theorem _root_.solution (h : ListTailLog.Statement) : ListTailLogSmooth.Statement := by
  intro D X _ _ _ A R Om C₁
  have he1 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  obtain ⟨CE, hCE⟩ := h D A (regChartShift R) (fun x hx => by
    show Real.exp 1 ≤ R.r x + (Real.exp 1 - 1)
    linarith [R.one_le_r x hx]) Om (max C₁ 0)
  refine ⟨CE, fun th u hT => ?_⟩
  have hpot : ∀ i, IsPotential A (potForm (th i) (u i)) := fun i =>
    ReciprocityTheory.AnForm.M.isPotentialAdd A _ _ (hT i).1.th_pot
      (ReciprocityTheory.AnForm.M.isPotential_ofFun A _ (hT i).2)
  refine tailLogBound_of_le R.isOpen_Yo (regChartData_continuousOn_r R)
    (r' := (regChartShift R).r) (fun x _ => by show R.r x ≤ R.r x + (Real.exp 1 - 1); linarith)
    hpot (fun i => (hT i).1.nonneg) (hCE th u fun j => ?_)
  exact { (hT j).1 with
    le_u := fun x hx => by
      have h1 := R.one_le_r x hx
      have hl : Real.log (R.r x) ≤ Real.log (R.r x + (Real.exp 1 - 1)) :=
        Real.log_le_log (by linarith) (by linarith)
      have h0 := Real.log_nonneg h1
      have hu := (hT j).1.le_u x hx
      show -(max C₁ 0 * Real.log (R.r x + (Real.exp 1 - 1))) ≤ u j x
      nlinarith [le_max_left C₁ 0, le_max_right C₁ 0] }
end ListTailLogSmooth
end GroundTheory.Heights₂.Heights.AnalyticLimit
