-- Prove2me | solution 2 for Formalism.H.dualEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:52:47.177146+00:00
-- url     : https://prove2.me/submissions/4b710ed4-6fd2-4bcb-a736-0a0640cd6a00

import Mathlib
import Definitions.hex_7a.hex_5c.Def_Formalism_LatticeTheta_LatticeSummableDecay
import Definitions.hex_bc.hex_b6.Def_Formalism_LatticeTheta_LatticeThetaProofs_InnerDualVecBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Complex
open scoped RealInnerProductSpace
noncomputable section
open Formalism Formalism.H
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem solution (e : Module.Basis ι ℝ V) (m : ι → ℤ) :
    ((dualEquiv e m : dual (Submodule.span ℤ (Set.range e))) : V) = dualVec e m := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold dualVec; first | rfl | simp_all | ring | omega | grind | aesop)
