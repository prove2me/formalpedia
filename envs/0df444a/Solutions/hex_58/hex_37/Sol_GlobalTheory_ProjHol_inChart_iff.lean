-- Prove2me | solution 1 for GlobalTheory.ProjHol.inChart_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:13:00.348185+00:00
-- url     : https://prove2.me/submissions/3a97705e-d2b7-46b8-9e7e-a0961a900966

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_90.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyNhdsNEInChart
import Theorems.hex_db.hex_63.Thm_GlobalTheory_HolHom_le_basicOpen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ProjSpace
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ProjHol
variable {N : ℕ}
namespace GlobalTheory.ProjHol
theorem _root_.solution {x : Sp ℂ ⟶ PSpace ℂ N} {i : Fin (N + 1)} (hi : InChart x i) (j : Fin (N + 1)) :
    InChart x j ↔ rv x i j ≠ 0 := by
  rw [rv, ← GlobalTheory.HolHom.le_basicOpen_iff x hi, ratio, basicOpen_ratioOn, Scheme.Hom.preimage_inf, le_inf_iff]
  exact ⟨fun h => ⟨hi, h⟩, fun h => h.2⟩
end GlobalTheory.ProjHol
