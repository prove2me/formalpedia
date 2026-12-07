-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnfoldingAlt.Ti.ti_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:26.896992+00:00
-- url     : https://prove2.me/submissions/6c8bf1a6-6aec-40eb-9d73-bfd2e34b4215

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_1d.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInvProperties

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.Ti
namespace GlobalTheory.CompanionTheory.UnfoldingAlt.Ti
theorem _root_.solution {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {n : ℕ} :
    Continuous (ti : GL (Fin n) R → GL (Fin n) R) := by
  rw [Units.continuous_iff]
  constructor
  · exact (Units.continuous_coe_inv).matrix_transpose
  · exact (Units.continuous_val).matrix_transpose
end GlobalTheory.CompanionTheory.UnfoldingAlt.Ti
