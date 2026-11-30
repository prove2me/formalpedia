-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.right_wedge_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:44:10.41519+00:00
-- url     : https://prove2.me/submissions/ab9db797-a38b-4241-97df-a1284526734d

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Theorems.hex_38.hex_93.Thm_Formalism_MainNotions_LemmaBAlt_exterior_wedge_apply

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
theorem _root_.solution (x : Fin n → P) (K : Finset (Fin n) → P) : wedgeR x K = ∑ m, x m • exteriorWedge P m K := by
  funext J
  rw [Finset.sum_apply]
  unfold wedgeR
  rw [← Finset.sum_subset (Finset.subset_univ J)]
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [Pi.smul_apply, exterior_wedge_apply, if_pos hm, smul_eq_mul]; unfold exteriorSign; ring
  · intro m _ hm
    rw [Pi.smul_apply, exterior_wedge_apply, if_neg hm, smul_zero]
end Formalism.MainNotions.LemmaBAlt
