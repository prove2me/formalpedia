-- Prove2me | solution 1 for PositivityTheory.KB.TwAG.transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:27:41.673564+00:00
-- url     : https://prove2.me/submissions/242a2b09-3da1-490b-a7e3-6d1320f999d2

import Mathlib
import Definitions.hex_b7.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BasicForm
import Definitions.hex_3f.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SmoothCompositionIdentity_ContDiffAtComp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology ContinuousAlternatingMap
open scoped ContDiff
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.TwAG
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {q : ℕ}
namespace PositivityTheory.KB.TwAG
theorem _root_.solution (A : V →L[ℝ] V) {h : V} (o : V → V [⋀^Fin q]→L[ℝ] ℝ) (hc : ContDiffAt ℝ ∞ o (A h))
    (h0 : extDeriv o (A h) = 0) (ho : ∀ᶠ x in 𝓝 h, (o (A x)).compContinuousLinearMap A = o x) :
    ContDiffAt ℝ ∞ o h ∧ extDeriv o h = 0 := by
  have hfd : ∀ x, fderiv ℝ (⇑A) x = A := fun x => A.fderiv
  have heq : (fun x => (o (A x)).compContinuousLinearMap (fderiv ℝ (⇑A) x)) =ᶠ[𝓝 h] o := by
    filter_upwards [ho] with x hx
    rw [hfd]
    exact hx
  have hcA : ContDiffAt ℝ ∞ (fun x => o (A x)) h := hc.comp h A.contDiff.contDiffAt
  have hsm : ContDiffAt ℝ ∞ (fun x => (o (A x)).compContinuousLinearMap (fderiv ℝ (⇑A) x)) h := by
    simp only [hfd]
    exact (ContinuousAlternatingMap.compContinuousLinearMapCLM A).contDiff.contDiffAt.comp h hcA
  refine ⟨hsm.congr_of_eventuallyEq heq.symm, ?_⟩
  rw [← heq.extDeriv_eq, extDeriv_pullback (r := ∞) (hc.differentiableAt (by simp))
    A.contDiff.contDiffAt
    (by simp; exact ENat.LEInfty.out), h0]
  ext v
  simp
end PositivityTheory.KB.TwAG
