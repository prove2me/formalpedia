-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.total_wedge_anticommute_wedge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:12:58.111931+00:00
-- url     : https://prove2.me/submissions/0c97930f-3d05-4608-ae21-f222ba4f2f2a

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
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
theorem _root_.solution (v : Fin n → P) (b : Fin n) : totalWedge v * exteriorWedge P b = -(exteriorWedge P b * totalWedge v) := by
  unfold totalWedge
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, wedge_anticommute m b, smul_neg]
end Formalism.MainNotions.LemmaBAlt
