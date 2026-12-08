-- Prove2me | solution 3 for GlobalTheory.EtC.FreeActSum.rootUnit_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:39:26.286395+00:00
-- url     : https://prove2.me/submissions/2b22fdf5-9373-414c-a92f-5cc9e8c8e6f1

import Mathlib
import Definitions.hex_f7.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecEqZeroOfLoc
import Definitions.hex_bf.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootPowUnitSubProdProperties
import Definitions.hex_a5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootFreeActionFinsuppSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.KummerSplit
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.FreeActSum
theorem solution {q : ℕ} [NeZero q] {A : Type} [CommRing A] (ζ : Prim q A) :
    ((rootUnit ζ : Aˣ) : A) = ζ.1 := by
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
