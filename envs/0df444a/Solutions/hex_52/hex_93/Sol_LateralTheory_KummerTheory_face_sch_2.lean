-- Prove2me | solution 2 for LateralTheory.KummerTheory.face_sch
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:29:51.176482+00:00
-- url     : https://prove2.me/submissions/13af74ac-be8b-4fd3-a6c4-75dc7d2df68f

import Definitions.hex_e7.hex_47.Def_Development_EtaleCohomology_KummerTheory_DictPfEv
import Definitions.hex_0a.hex_48.Def_Development_EtaleCohomology_KummerTheory_DictNormalPf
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
open LateralTheory LateralTheory.KummerTheory
theorem solution {X U : Scheme.{0}} {p : ℕ} (x : Sx (sch.obj X) (p + 1) U) (i : Fin (p + 2)) :
    ((sch.obj X).δ i).app (op U) x = up x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
