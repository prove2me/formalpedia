-- Prove2me | solution 3 for GlobalTheory.LKTorus.conjId_ratId
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:59:32.782933+00:00
-- url     : https://prove2.me/submissions/a033a15f-3996-49cb-8374-e83be9c703d7

import Mathlib
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSub
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_89.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdFMapAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
open GlobalTheory GlobalTheory.LKTorus
variable (L : Type) [Field L] [NumberField L]
theorem solution (c : L →ₐ[ℚ] L) (a : Lˣ) :
    conjId c (ratId ℚ L a) = ratId ℚ L (Units.map (c : L →+* L).toMonoidHom a) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold toMonoidHom; first | rfl | ring | abel | norm_num | simp_all | grind)
