-- Prove2me | solution 2 for LateralTheory.KummerTheory.DegreeZeroClassRestriction.res_ofHom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:40:15.361595+00:00
-- url     : https://prove2.me/submissions/751152a3-13fc-40e7-a3f6-9350e59fd8b6

import Definitions.hex_7e.hex_bd.Def_Development_EtaleCohomology_KummerTheory_EtaleKummerDegreeZeroCohomologyOfTwistSectionCla
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Definitions.hex_a1.hex_46.Def_Development_EtaleCohomology_KummerTheory_ResNegZero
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.DegreeZeroClassRestriction
theorem solution {X U : Scheme.{0}} (x : Sx (sch.obj X) 0 U) : Sx.res (asHom x) (ofHom (𝟙 X)) = x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
