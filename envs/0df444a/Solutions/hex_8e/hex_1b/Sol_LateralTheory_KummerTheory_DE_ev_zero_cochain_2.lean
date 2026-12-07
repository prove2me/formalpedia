-- Prove2me | solution 2 for LateralTheory.KummerTheory.DE.ev_zero_cochain
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:36:11.949109+00:00
-- url     : https://prove2.me/submissions/5391bc36-3b1f-4ff8-8e43-28af40094368

import Definitions.hex_1b.hex_f6.Def_Development_EtaleCohomology_KummerTheory_DictPf
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Definitions.hex_2a.hex_93.Def_Development_EtaleCohomology_KummerTheory_DictExistPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.DE
variable {R : Type} [CommRing R] {I : Cx R} {X : Scheme.{0}} {n : ℤ}
theorem solution {E : Spc} (p : ℕ) (s : ℤ) (h : -(p : ℤ) + n = s) (U : Scheme.{0}) (x : Sx E p U) :
    ev (0 : Cochain ((chains R).obj E) I n) p s h U x = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
