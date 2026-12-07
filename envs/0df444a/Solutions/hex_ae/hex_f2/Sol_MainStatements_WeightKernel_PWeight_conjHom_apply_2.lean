-- Prove2me | solution 2 for MainStatements.WeightKernel.PWeight.conjHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:11:02.100427+00:00
-- url     : https://prove2.me/submissions/59339707-9974-457c-8b0a-abc6785914a7

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ClosedGraph
import Definitions.hex_12.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqOfNearOfCharpolyEq
import Definitions.hex_dd.hex_1c.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.Orb Matrix
open scoped ContDiff ComplexConjugate
noncomputable section
open MainStatements MainStatements.WeightKernel MainStatements.WeightKernel.PWeight
variable {n : ℕ}
theorem solution {H : Type} [Group H] (ι : H →* Matrix (Fin n) (Fin n) ℂ) (Q P : Matrix (Fin n) (Fin n) ℂ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (g : H) : conjHom ι Q P hPQ hQP g = Q * ι g * P := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
