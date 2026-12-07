-- Prove2me | solution 2 for GlobalTheory.EtC.KummerSplit.tripP.get_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:35:00.047439+00:00
-- url     : https://prove2.me/submissions/fd7d0454-f556-4af7-8c06-85856d587585

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_f7.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecEqZeroOfLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KummerSplit
theorem solution {q : ℕ} {V U : Scheme.{0}} (g : V ⟶ U) (x : (tripP q).obj (op U)) :
    tripP.get ((tripP q).map g.op x) = (tripP.get x).map g.appTop.hom := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
