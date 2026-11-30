-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.exists_variableChange_eq_weierstrassCurve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T04:52:24.491537+00:00
-- url     : https://prove2.me/submissions/9d571ee0-d2a3-4a4e-b5fa-ded4e42c9b9c

import Mathlib
import Definitions.hex_4f.hex_42.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariant
import Definitions.hex_50.hex_dd.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantSurjective
import Theorems.hex_4f.hex_75.Thm_GroundTheory_Global_Elliptic_exists_variableChange_eq_weierstrassCurve_latticeOfTau

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Complex UpperHalfPlane ModularForm EisensteinSeries MatrixGroups Filter Topology Set
open scoped PeriodPair Real Modular
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (W : WeierstrassCurve ℂ) [W.IsElliptic] :
    ∃ L : PeriodPair, ∃ C : WeierstrassCurve.VariableChange ℂ, C • W = weierstrassCurve L := by
  obtain ⟨τ, C, hC⟩ := exists_variableChange_eq_weierstrassCurve_latticeOfTau W
  exact ⟨latticeOfTau τ, C, hC⟩
end GroundTheory.Global.Elliptic
