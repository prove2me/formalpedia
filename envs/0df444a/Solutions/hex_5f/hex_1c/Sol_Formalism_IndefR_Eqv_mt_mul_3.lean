-- Prove2me | solution 3 for Formalism.IndefR.Eqv.mt_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:59:30.599852+00:00
-- url     : https://prove2.me/submissions/fbdba8a3-0e7c-4dcb-a6cd-fadcda584a92

import Definitions.hex_d9.hex_9a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ThetaGrowthRatNorm
import Definitions.hex_53.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GrowthNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem solution (V : HSp D) (a b : GA D V) : mt V (a * b) = mt V a * mt V b := by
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
