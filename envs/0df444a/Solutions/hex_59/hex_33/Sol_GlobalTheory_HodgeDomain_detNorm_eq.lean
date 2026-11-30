-- Prove2me | solution 1 for GlobalTheory.HodgeDomain.detNorm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:07:11.76017+00:00
-- url     : https://prove2.me/submissions/55251a14-4ab1-4ef8-adce-5c0c59291f87

import Mathlib
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_8c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HPInvEqForm
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CurvNormNonneg
import Theorems.hex_57.hex_29.Thm_GlobalTheory_HodgeDomain_det_hodge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.HodgeDomain
variable {ι : Type} [Fintype ι] {p q : ℕ}
namespace GlobalTheory.HodgeDomain
theorem _root_.solution (c : ι → ℝ) (s : ℂ) {z : Pt ι p q} (hz : z ∈ DomI ι p q) (τ : ι) :
    detNorm c s z τ = ‖s‖ * Real.sqrt (c τ ^ (p + q)) := by
  unfold detNorm hodgeI
  rw [det_hodge (c τ) (hz τ), ← Complex.ofReal_pow, Complex.ofReal_re]
end GlobalTheory.HodgeDomain
