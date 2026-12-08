-- Prove2me | solution 3 for PI.IsoDerivBFintype.applyAt0_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:33:38.281857+00:00
-- url     : https://prove2.me/submissions/af66393c-6dee-4b3b-b839-f99d0ea88c03

import Mathlib
import Definitions.hex_79.hex_ac.Def_Formalism_PeriodIntegrals_IsoDerivB
import Definitions.hex_51.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDerivative_ExistsOePerm
import Definitions.hex_fd.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDerivative_ApplyAt0EqSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open PI PI.IsoDerivBFintype
open PI.IsoDerivB
variable {T : Type} [Fintype T] {N N' : ℕ} (Θ : VC T N N' → ℂ)
theorem solution : applyAt0 (0 : MvPolynomial (Idx T N N') ℂ) Θ = 0 := by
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
  | (try unfold MvPolynomial; try unfold Idx; first | rfl | simp_all | ring | omega | grind | aesop)
