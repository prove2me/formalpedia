-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.JacB.contDiffAt_of_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:49:58.802753+00:00
-- url     : https://prove2.me/submissions/aecb61c5-064f-4b07-a57f-d3568a86e253

import Definitions.hex_7c.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarAct
import Definitions.hex_0d.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ProdShcSqEqJacPow
import Definitions.hex_80.hex_8b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacBaseA
import Theorems.hex_45.hex_a0.Thm_ReciprocityTheory_ChartRestriction_DS_JacB_contDiff_exp_alg
import Theorems.hex_8d.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_JacB_hasFDerivAt_exp_alg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS.JacB
variable {E 𝔸 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [CompleteSpace 𝔸]
namespace ReciprocityTheory.ChartRestriction.DS.JacB
theorem _root_.solution [FiniteDimensional ℝ 𝔸] {f : E → 𝔸} {z : E} (hf : ContinuousAt f z)
    (hg : ContDiffAt ℝ 1 (fun w => NormedSpace.exp (f w)) z)
    (hi : Function.Injective (fderiv ℝ (NormedSpace.exp : 𝔸 → 𝔸) (f z))) :
    ContDiffAt ℝ 1 f z := by
  let e : 𝔸 ≃L[ℝ] 𝔸 :=
    (LinearEquiv.ofInjectiveEndo
      (fderiv ℝ (NormedSpace.exp : 𝔸 → 𝔸) (f z) : 𝔸 →ₗ[ℝ] 𝔸) hi).toContinuousLinearEquiv
  have he : (e : 𝔸 →L[ℝ] 𝔸) = fderiv ℝ (NormedSpace.exp : 𝔸 → 𝔸) (f z) := by
    ext v; rfl
  have hd : HasFDerivAt (NormedSpace.exp : 𝔸 → 𝔸) (e : 𝔸 →L[ℝ] 𝔸) (f z) := by
    rw [he]; exact hasFDerivAt_exp_alg _
  have hc : ContDiffAt ℝ 1 (NormedSpace.exp : 𝔸 → 𝔸) (f z) := contDiff_exp_alg.contDiffAt
  have h1 := hc.to_localInverse hd one_ne_zero
  have h2 := (hc.hasStrictFDerivAt' hd one_ne_zero).eventually_left_inverse
  have h3 := ContDiffAt.comp z (g := hc.localInverse hd one_ne_zero) h1 hg
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hf.eventually h2] with w hw
  exact hw.symm
end ReciprocityTheory.ChartRestriction.DS.JacB
