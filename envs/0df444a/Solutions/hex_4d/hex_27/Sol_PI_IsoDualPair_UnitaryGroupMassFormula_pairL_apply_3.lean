-- Prove2me | solution 3 for PI.IsoDualPair.UnitaryGroupMassFormula.pairL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:31:31.599547+00:00
-- url     : https://prove2.me/submissions/14f888bd-a482-4e29-b34c-c31de319902a

import Mathlib
import Definitions.hex_5b.hex_8f.Def_Formalism_PeriodIntegrals_IsoDualPair
import Definitions.hex_fa.hex_46.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDualPair_SymmetricMeasureL2NormEqResolutionL2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open PI PI.IsoDualPair PI.IsoDualPair.UnitaryGroupMassFormula
open PI.IsoDualPair
variable {Lt : Type} [Fintype Lt] {N : ℕ} {nu : Lt → YoungDiagram}
theorem solution (φ ψ : Vnu N nu) : pairL φ ψ = prC (φ : LaC N nu) ψ := by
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
  | (try unfold LaC; first | rfl | simp_all | ring | omega | grind | aesop)
