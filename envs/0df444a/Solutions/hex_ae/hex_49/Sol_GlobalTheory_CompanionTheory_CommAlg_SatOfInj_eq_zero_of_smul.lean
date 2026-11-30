-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CommAlg.SatOfInj.eq_zero_of_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:20:45.258345+00:00
-- url     : https://prove2.me/submissions/9c8a00c2-84ca-429b-aa2f-1fb639c2d672

import Mathlib
import Definitions.hex_b4.hex_af.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemMaxSmulTopIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CommAlg GlobalTheory.CompanionTheory.CommAlg.SatOfInj
namespace GlobalTheory.CompanionTheory.CommAlg.SatOfInj
theorem _root_.solution {R M : Type} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    [Module.IsTorsionFree R M] {a : R} (ha : a ≠ 0) {z : M} (h : a • z = 0) : z = 0 :=
  (smul_eq_zero.mp h).resolve_left ha
end GlobalTheory.CompanionTheory.CommAlg.SatOfInj
