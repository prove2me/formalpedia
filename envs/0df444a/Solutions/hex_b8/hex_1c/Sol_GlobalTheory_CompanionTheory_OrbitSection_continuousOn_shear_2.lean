-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.OrbitSection.continuousOn_shear
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:32:00.478097+00:00
-- url     : https://prove2.me/submissions/ff84eafd-aa14-4a53-925e-2343bf1d4c28

import Mathlib
import Definitions.hex_82.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalContinuousSectionVecMulOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OrbitSection
variable {k : Type} [Field k] [TopologicalSpace k] [IsTopologicalDivisionRing k] {n : ℕ}
theorem solution (j : Fin n) (ζ : Fin n → k) {N : Set (Fin n → k)} {c : (Fin n → k) → k}
    (hc : ContinuousOn c N) : ContinuousOn (fun ξ => shear j (c ξ) ζ ξ) N := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold shear; first | fun_prop | continuity | measurability | simp_all | aesop)
