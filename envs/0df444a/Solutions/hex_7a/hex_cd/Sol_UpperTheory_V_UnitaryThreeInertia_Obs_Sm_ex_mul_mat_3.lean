-- Prove2me | solution 3 for UpperTheory.V.UnitaryThreeInertia.Obs.Sm.ex_mul_mat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:34:14.320536+00:00
-- url     : https://prove2.me/submissions/7a0319fe-515c-4100-b986-ad0953c45ec2

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
import Definitions.hex_87.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TriangularConditionAtLOfFirstOrderDeformation
import Definitions.hex_ef.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocAtDeformD
import Definitions.hex_05.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocAtDeformU
import Definitions.hex_9f.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsSetLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Obs
variable {O R N : Type} [CommRing O] [CommRing R] [IsLocalRing R] [Algebra O R] [AddCommGroup N] [Module O N]
  {D : Type} [Group D]
variable {ε : N →ₗ[O] R}
theorem solution (h : Sm ε) (Y : Matrix (Fin 3) (Fin 3) N) (x : GG 3 R) :
    (h.ex Y * x).mat = (1 + Y.map ε) * x.mat := by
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
  | (try unfold h.ex; try unfold mat; try unfold Y.map; first | rfl | omega | ring | norm_num | simp_all | grind)
