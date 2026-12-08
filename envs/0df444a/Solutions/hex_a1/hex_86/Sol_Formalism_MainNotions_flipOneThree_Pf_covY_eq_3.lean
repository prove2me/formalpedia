-- Prove2me | solution 3 for Formalism.MainNotions.flipOneThree.Pf.covY_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:36:15.828212+00:00
-- url     : https://prove2.me/submissions/1557c5ed-de25-425b-be16-f0cc2e99875e

import Definitions.hex_6e.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ModelIdentificationOfExplicitMap
import Definitions.hex_d9.hex_e1.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ShapeCovering_CovWeyl
import Definitions.hex_1f.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ShapeCovering_CovDet
import Definitions.hex_bc.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TieDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial
theorem solution (K : Type) [Field K] (m : ℕ) : ShapeCovering.covY K m = covY K m := by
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
  | (try unfold ShapeCovering.covY; try unfold covY; first | rfl | omega | ring | norm_num | simp_all | grind)
