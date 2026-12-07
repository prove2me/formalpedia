-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.RF.rowShift_C
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:01:13.863178+00:00
-- url     : https://prove2.me/submissions/2403fc17-c8e8-4c58-8c53-adee19cbf667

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
