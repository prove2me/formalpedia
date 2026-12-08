-- Prove2me | solution 3 for Formalism.L2.FormalSeriesBounds.RF.rowShift_C
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:42:42.568972+00:00
-- url     : https://prove2.me/submissions/edee28e3-b727-4610-9d7e-27b04f75a49d

import Definitions.hex_6d.hex_0e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieMemC
import Definitions.hex_82.hex_c1.Def_Formalism_LocalToGlobal_CharacterGerms_NormOneRowInvariant
import Definitions.hex_f9.hex_68.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieMemCInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.RF
open Formalism.IncomingBounds Formalism.L2.Pj MvPolynomial
variable {T : Type} {r : T → ℕ} {n : ℕ} {C : Type} [Field C]
theorem solution (σ : T) (i i' : Fin (r σ)) (t z : C) :
    rowShift r n C σ i i' t (MvPolynomial.C z) = MvPolynomial.C z := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold rowShift; try unfold MvPolynomial.C; first | rfl | omega | ring | norm_num | simp_all | grind)
