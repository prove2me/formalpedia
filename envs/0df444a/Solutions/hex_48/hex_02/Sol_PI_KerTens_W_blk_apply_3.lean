-- Prove2me | solution 3 for PI.KerTens.W.blk_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:43:24.804458+00:00
-- url     : https://prove2.me/submissions/0d1e2028-3288-4532-ad5d-a5b81b39ee04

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
  | (try unfold blk; first | rfl | simp_all | ring | omega | grind | aesop)
