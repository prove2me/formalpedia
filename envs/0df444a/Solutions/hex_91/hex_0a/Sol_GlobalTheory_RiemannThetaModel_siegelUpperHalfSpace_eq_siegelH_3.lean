-- Prove2me | solution 3 for GlobalTheory.RiemannThetaModel.siegelUpperHalfSpace_eq_siegelH
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:45:42.773082+00:00
-- url     : https://prove2.me/submissions/bbe011e4-9174-4488-88c5-15da7ca63a1a

import Mathlib
import Definitions.hex_69.hex_88.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsEventuallyNormRiemannThetaTermLe
import Definitions.hex_a0.hex_03.Def_ReciprocityTheory_ThetaQuasiPeriods_Change
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_12.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_NormSqRiemannThetaMulExpPeriodic
import Theorems.hex_7a.hex_ca.Thm_GlobalTheory_siegelUpperHalfSpace_eq_siegelH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Matrix
open scoped Real
noncomputable section
open GlobalTheory GlobalTheory.RiemannThetaModel
variable {ι : Type*} [Fintype ι]
theorem solution :
    siegelUpperHalfSpace ι = ReciprocityTheory.PTheta.SiegelH ι := by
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
  | (try unfold siegelUpperHalfSpace; try unfold ReciprocityTheory.PTheta.SiegelH; first | rfl | ring | abel | norm_num | simp_all | grind)
