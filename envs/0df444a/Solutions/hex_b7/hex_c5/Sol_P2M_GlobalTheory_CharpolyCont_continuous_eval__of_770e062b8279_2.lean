-- Prove2me | solution 2 for P2M_GlobalTheory_CharpolyCont_continuous_eval__of_770e062b8279
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:30:13.84187+00:00
-- url     : https://prove2.me/submissions/be8656fc-2d16-46d4-bad5-6d832d5becbe

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_4c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCharpolyCoeffMulLeftFiniteAdelesAwayP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.CharpolyCont
theorem solution {X R : Type*} [TopologicalSpace X] [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {σ : Type*} (f : ℤ →+* R) (P : MvPolynomial σ ℤ) (x : X → σ → R)
    (hx : ∀ i, Continuous fun t => x t i) : Continuous fun t => MvPolynomial.eval₂ f (x t) P := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold MvPolynomial; first | fun_prop | continuity | measurability | simp_all | aesop)
