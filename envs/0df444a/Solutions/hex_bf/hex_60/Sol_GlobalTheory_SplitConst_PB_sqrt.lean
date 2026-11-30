-- Prove2me | solution 1 for GlobalTheory.SplitConst.PB.sqrt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:17:08.858504+00:00
-- url     : https://prove2.me/submissions/8213a329-977b-4599-8ec0-aabd14f873a5

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_32.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsBoundedByPowerOfAtLeastTwoInvD4ep0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory GlobalTheory.SplitConst
variable {X a b : ℝ} {i j : ℕ}
namespace GlobalTheory.SplitConst
namespace PB
theorem _root_.solution (h : PB X i a) : PB X i (Real.sqrt a) := by
  refine ⟨h.1, Real.sqrt_nonneg _, ?_⟩
  have h1 : 1 ≤ X ^ i := one_le_pow₀ (by linarith [h.1])
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith [h.2.2]
end PB
end GlobalTheory.SplitConst
