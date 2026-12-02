-- Prove2me | solution 1 for Formalism.L2.Pj.I2FramePointLemmas.contDiffAt_of_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:43:30.377316+00:00
-- url     : https://prove2.me/submissions/6625445b-cd51-42e0-bc11-af4b60f3f828

import Definitions.hex_d2.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyHolds
import Definitions.hex_0d.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContDiffOfDifferentiableFd
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_a0.hex_1f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ContDiffAtOfDiff
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_8a.hex_1c.Thm_ReciprocityTheory_AnForm_Osgood_osgood
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_25.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_I2_soPsi_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.soPsi_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.I2FramePointLemmas
open ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.PullbackSections NumberField
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace Formalism.L2.Pj.I2FramePointLemmas
theorem _root_.solution {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {F : W → ℂ} (hF : Differentiable ℂ F) (x : W) : ContDiffAt ℂ ω F x := by
  let e : W ≃L[ℂ] (Fin (Module.finrank ℂ W) → ℂ) :=
    (Module.finBasis ℂ W).equivFun.toContinuousLinearEquiv
  have h1 : Differentiable ℂ (F ∘ e.symm) := hF.comp e.symm.differentiable
  have h2 : AnalyticOnNhd ℂ (F ∘ e.symm) Set.univ :=
    ReciprocityTheory.AnForm.Osgood.osgood _ _ _ isOpen_univ h1.differentiableOn
  have h3 : ContDiff ℂ ω (F ∘ e.symm) := by
    rw [← contDiffOn_univ]
    exact h2.contDiffOn uniqueDiffOn_univ
  have : F = (F ∘ e.symm) ∘ e := by ext y; simp
  rw [this]
  exact (h3.comp e.contDiff).contDiffAt
end Formalism.L2.Pj.I2FramePointLemmas
