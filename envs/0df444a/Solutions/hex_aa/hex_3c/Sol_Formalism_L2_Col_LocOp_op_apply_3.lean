-- Prove2me | solution 3 for Formalism.L2.Col.LocOp.op_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:42:50.265499+00:00
-- url     : https://prove2.me/submissions/e7b52fbb-ac7b-417a-986d-624e05c11227

import Mathlib
import Definitions.hex_dc.hex_3a.Def_Formalism_LocalToGlobal_Divisibility_ClassSumBridge
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.DivisionValues Formalism.L2.DIV
attribute [instance] GSD.grpG GSD.actD GSD.addV GSD.modV GSD.modOV GSD.towV GSD.finιV GSD.decιV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.L2.Col.LocOp
variable {S S' : GSD K} (A : LocOp S S')
theorem solution (φ : S.EqFun) (d' : S'.D) :
    ((A.op φ : S'.EqFun) : S'.D → S'.V) d' = (A.ker d').sum fun d k => k ((φ : S.D → S.V) d) := by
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
  | (try unfold S.D; try unfold S.V; first | rfl | simp_all | ring | omega | grind | aesop)
