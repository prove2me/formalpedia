-- Prove2me | solution 1 for P2M_ReciprocityTheory_AnForm_P_TailChernBound_levi_smul__935fdb474426
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:47:02.499449+00:00
-- url     : https://prove2.me/submissions/e5a5dd9d-1018-43dc-8bb9-540cda595fc0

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
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open Filter Topology MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
noncomputable section
open ReciprocityTheory.AnForm.P.TailChernBound
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace ReciprocityTheory.AnForm.P.TailChernBound
theorem _root_.solution {f : (Fin e → ℂ) → ℝ} {z : Fin e → ℂ} (c : ℝ) (hf : ContDiffAt ℝ 2 f z)
    (w : Fin e → ℂ) : levi (fun y => c * f y) z w = c * levi f z w := by
  have hd : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y :=
    (hf.eventually (by decide)).mono fun y hy => hy.differentiableAt two_ne_zero
  have hdd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2 : fderiv ℝ (fun y => c * f y) =ᶠ[𝓝 z] fun y => c • fderiv ℝ f y :=
    hd.mono fun y hy => (hy.hasFDerivAt.const_mul c).fderiv
  have h3 : fderiv ℝ (fderiv ℝ (fun y => c * f y)) z = c • fderiv ℝ (fderiv ℝ f) z := by
    rw [h2.fderiv_eq]
    exact (hdd.hasFDerivAt.const_smul c).fderiv
  unfold levi
  rw [h3]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring
end ReciprocityTheory.AnForm.P.TailChernBound
