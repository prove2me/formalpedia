-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.strip_conn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T11:39:23.804285+00:00
-- url     : https://prove2.me/submissions/c47034cc-b61f-4600-9c70-066431febeec

import Definitions.hex_c4.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_AssemblyAlt
import Definitions.hex_40.hex_c4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_NullTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps
variable {m n : ℕ}
namespace PositivityTheory.Rg.Sw.FFTSteps
theorem _root_.solution (δ : ℝ) : IsPreconnected {z : ℂ | |z.im| < δ} := by
  have e : {z : ℂ | |z.im| < δ} = Complex.imLm ⁻¹' Set.Ioo (-δ) δ := by
    ext z; simp [abs_lt]
  rw [e]
  exact ((convex_Ioo (-δ) δ).linear_preimage Complex.imLm).isPreconnected
end PositivityTheory.Rg.Sw.FFTSteps
