-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.TailBoundAlt.mInt_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:47:44.016472+00:00
-- url     : https://prove2.me/submissions/4c853e4f-c9b3-4a9b-a422-42a2acde1a65

import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_f9.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLLocalStatement
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_52.hex_50.Def_ReciprocityTheory_AnalyticForms_LeviForms_PullDominateStatement
import Definitions.hex_56.hex_8e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftB
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Theorems.hex_1d.hex_94.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_mInt_zero
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_d4.hex_e7.Thm_ReciprocityTheory_AnForm_M_mIntLinear
import Theorems.hex_22.hex_e1.Thm_ReciprocityTheory_AnForm_M_mIntNonneg
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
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
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open Filter Topology MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
noncomputable section
open ReciprocityTheory.AnForm.P.TailBoundAlt
namespace ReciprocityTheory.AnForm.P.TailBoundAlt
theorem _root_.solution {d : ℕ} {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (B : FinHolAtlas d Y) (Ψ : Fin d → LocPot Y) (hΨ : ∀ i, IsPotential B (Ψ i))
    (hΨp : ∀ i, IsPsh B (Ψ i)) (g : Y → ℝ) (hg : Continuous g) (a : ℝ) (hga : ∀ y, -a ≤ g y) :
    -a * mInt B Ψ (fun _ => 1) ≤ mInt B Ψ g := by
  have h0 := mIntNonneg B Ψ hΨ hΨp (fun y => 1 * g y + (fun _ => a) y) (fun y => by
    simp only [one_mul]; linarith [hga y])
  have hl := mIntLinear B Ψ hΨ 1 g (fun _ => a) (mIntegrableCont B Ψ hΨ g hg)
    (mIntegrableCont B Ψ hΨ _ continuous_const)
  have hl2 := mIntLinear B Ψ hΨ a (fun _ => 1) (fun _ => 0)
    (mIntegrableCont B Ψ hΨ _ continuous_const) (mIntegrableCont B Ψ hΨ _ continuous_const)
  have hz := mInt_zero B Ψ
  have ha : mInt B Ψ (fun _ => a) = a * mInt B Ψ (fun _ => 1) := by
    have e1 : (fun _ : Y => a) = fun x => a * (fun _ : Y => (1 : ℝ)) x + (fun _ : Y => (0 : ℝ)) x := by
      funext x; ring
    rw [e1, hl2, hz, add_zero]
  rw [hl, ha] at h0
  linarith
end ReciprocityTheory.AnForm.P.TailBoundAlt
