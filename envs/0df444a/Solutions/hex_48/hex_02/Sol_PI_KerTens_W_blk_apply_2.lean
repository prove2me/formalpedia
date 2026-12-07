-- Prove2me | solution 2 for PI.KerTens.W.blk_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:49:06.392035+00:00
-- url     : https://prove2.me/submissions/9569d5c2-c80b-4112-9955-4c5118cb2794

import Mathlib
import Definitions.hex_58.hex_db.Def_Formalism_PeriodIntegrals_KerTens
import Definitions.hex_c0.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TensorSpanning_MatHHOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open PI PI.KerTens PI.KerTens.W
open Formalism.L2.Th1.H (Sesq matH alphaQ qOf opU Th fixedBy)
theorem solution {n : Type} {N N' : ℕ} (b : Fin N' × Fin N) (x : n → ℂ) (τ : n) (i : Fin N') (j : Fin N) :
    blk b x τ i j = if (i, j) = b then x τ else 0 := by 
  rfl
