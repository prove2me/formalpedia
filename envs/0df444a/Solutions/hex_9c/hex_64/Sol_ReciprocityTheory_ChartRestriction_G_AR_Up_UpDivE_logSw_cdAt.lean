-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivE.logSw_cdAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:59:02.145157+00:00
-- url     : https://prove2.me/submissions/a8351530-faf7-471d-8ac7-b9452a4e26a8

import Definitions.hex_37.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_UpDivStatementPfD
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_3d.hex_df.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfE
import Definitions.hex_06.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfE
import Definitions.hex_b3.hex_b5.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_LogNormSq
import Definitions.hex_41.hex_a3.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxC
import Definitions.hex_fc.hex_9e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_UpDivStatementPfE
import Theorems.hex_0e.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_UpDivE_w_hol
import Theorems.hex_54.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isOpen_OmF
import Theorems.hex_a3.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_contDiffAt_of_punct
import Theorems.hex_86.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_isOpen_OmF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivE
open NumberField Complex Topology Filter ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates UpDivD
open scoped ContDiff
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (X : Data E r) (Xa : ArchInM X) (x0 : Frame X.Ψ r) (bb : ℝ)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivE
theorem _root_.solution {z : V (nd X)} (hz : z ∈ OmF X x0) :
    ContDiffAt ℝ ∞ (fun y => Real.log (Sw X Xa x0 y)) z := by
  have hopen := ReciprocityTheory.ChartRestriction.G.AR.Up.OntoB.isOpen_OmF (X := X) (x0 := x0)
  have hk : ∀ k, ContDiffAt ℝ ∞ (fun y => ‖Xa.w k (cpt X x0 y)‖ ^ 2) z := by
    intro k
    have hd := w_hol X Xa x0 k
    have h1 : ContDiffAt ℂ ∞ (fun y => Xa.w k (cpt X x0 y)) z :=
      ReciprocityTheory.ChartRestriction.G.AR.Up.HE.contDiffAt_of_punct hopen hd hz
    exact (h1.restrict_scalars ℝ).norm_sq ℝ
  have hS : ContDiffAt ℝ ∞ (Sw X Xa x0) z := by
    have : Sw X Xa x0 = fun y => ∑ k, ‖Xa.w k (cpt X x0 y)‖ ^ 2 := rfl
    rw [this]
    exact ContDiffAt.sum fun k _ => hk k
  have hpos : 0 < Sw X Xa x0 z := by
    obtain ⟨k, hk0⟩ := Xa.w_nz _ hz
    exact Finset.sum_pos' (fun k _ => by positivity) ⟨k, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hk0) 2⟩
  exact hS.log hpos.ne'
end ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivE
