-- Prove2me | solution 3 for LateralTheory.KummerTheory.DegreeZeroClassRestriction.res_ofHom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:11:07.748081+00:00
-- url     : https://prove2.me/submissions/25467ea1-be27-4808-8c38-0d83a08ec06a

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
  | (try unfold Sx.res; try unfold asHom; try unfold ofHom; first | rfl | ring | abel | norm_num | simp_all | grind)
