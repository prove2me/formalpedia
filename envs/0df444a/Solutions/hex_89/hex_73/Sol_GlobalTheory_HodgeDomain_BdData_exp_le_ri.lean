-- Prove2me | solution 1 for GlobalTheory.HodgeDomain.BdData.exp_le_ri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:07:41.389383+00:00
-- url     : https://prove2.me/submissions/623c3884-1f6f-4b24-af62-a677947d1235

import Mathlib
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_8c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HPInvEqForm
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CurvNormNonneg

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
open GlobalTheory.HodgeDomain.BdData
variable {Γ : Subgroup (ι → GL (Fin p ⊕ Fin q) ℂ)} (B : BdData ι p q Γ)
namespace GlobalTheory.HodgeDomain.BdData
theorem _root_.solution (i : Fin B.m) {z : Pt ι p q} (hz : z ∈ DomI ι p q) : Real.exp 1 ≤ B.ri i z := by
  unfold ri
  have h1 := B.nrm_pos i z hz
  have h2 := B.nrm_le i z hz
  have h3 : Real.log (B.nrm i z ^ 2) ≤ 0 := Real.log_nonpos (by positivity) (pow_le_one₀ h1.le h2)
  linarith
end GlobalTheory.HodgeDomain.BdData
