-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnfoldingAlt.TrLevel.continuous_tiHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:09.701484+00:00
-- url     : https://prove2.me/submissions/42c64378-86b8-4cc2-a433-7f3633af4b53

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_84.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenSubgroupTransposeInvCompat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.TrLevel
namespace GlobalTheory.CompanionTheory.UnfoldingAlt.TrLevel
theorem _root_.solution : Continuous tiHom := by
  rw [Units.continuous_iff]
  constructor
  · exact (continuous_id.matrix_transpose).comp Units.continuous_coe_inv
  · exact (continuous_id.matrix_transpose).comp Units.continuous_val
end GlobalTheory.CompanionTheory.UnfoldingAlt.TrLevel
