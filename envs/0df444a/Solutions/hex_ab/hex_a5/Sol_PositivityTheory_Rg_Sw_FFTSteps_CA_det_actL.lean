-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.det_actL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:54:15.678674+00:00
-- url     : https://prove2.me/submissions/9c52b517-0d3b-4502-b2fc-4c46bced9f8c

import Mathlib
import Definitions.hex_c4.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_AssemblyAlt
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open scoped Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps PositivityTheory.Rg.Sw.FFTSteps.CA
variable {m n : ℕ}
namespace PositivityTheory.Rg.Sw.FFTSteps.CA
theorem _root_.solution (u : Matrix (Fin m) (Fin m) ℂ) : LinearMap.det (actL (n := n) u) = u.det ^ n := by
  let e := LinearEquiv.curry ℂ ℂ (Fin m) (Fin n)
  have hL : actL (n := n) u = (e : _ →ₗ[ℂ] _) ∘ₗ Matrix.toLin' (Matrix.kroneckerMap (· * ·) u (1 : Matrix (Fin n) (Fin n) ℂ)) ∘ₗ
      (e.symm : _ →ₗ[ℂ] _) := by
    apply LinearMap.ext; intro x; funext a i
    simp [actL, act, e, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [hL, LinearMap.det_conj, LinearMap.det_toLin', Matrix.det_kronecker]
  simp
end PositivityTheory.Rg.Sw.FFTSteps.CA
