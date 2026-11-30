-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.totalWedge_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:21:33.535145+00:00
-- url     : https://prove2.me/submissions/d878d8e0-b2e1-45d5-9bd7-4d8a3f5eef9e

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Theorems.hex_8d.hex_05.Thm_Formalism_MainNotions_LemmaBAlt_antisymmetric_double_sum_eq_zero
import Theorems.hex_a4.hex_c0.Thm_Formalism_MainNotions_LemmaBAlt_exterior_wedge_sq_zero
import Theorems.hex_87.hex_aa.Thm_Formalism_MainNotions_LemmaBAlt_wedge_anticommute


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {n : ℕ} {P : Type*} [CommRing P]
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (v : Fin n → P) : totalWedge v * totalWedge v = 0 := by
  unfold totalWedge
  rw [Finset.sum_mul_sum]
  refine antisymmetric_double_sum_eq_zero _ (fun a => ?_) (fun a b => ?_)
  · rw [smul_mul_smul_comm, exterior_wedge_sq_zero, smul_zero]
  · rw [smul_mul_smul_comm, smul_mul_smul_comm, wedge_anticommute a b, smul_neg, mul_comm (v a)]
end Formalism.MainNotions.LemmaBAlt
