-- Prove2me | solution 1 for GlobalTheory.SplitConst.PB.log_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:55:53.47734+00:00
-- url     : https://prove2.me/submissions/d52a8c58-047b-4a8c-a48e-11448f23b0e6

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
theorem _root_.solution {Z : ℝ} (h : PB (Real.exp Z) i a) (ha : 0 < a) : Real.log a ≤ i * Z := by
  have := Real.log_le_log ha h.2.2
  rwa [Real.log_pow, Real.log_exp] at this
end PB
end GlobalTheory.SplitConst
