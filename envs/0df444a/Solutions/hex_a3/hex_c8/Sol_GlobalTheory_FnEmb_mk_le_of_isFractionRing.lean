-- Prove2me | solution 1 for GlobalTheory.FnEmb.mk_le_of_isFractionRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:08:31.984534+00:00
-- url     : https://prove2.me/submissions/5e28319f-6950-4407-8cb1-441b28255508

import Mathlib
import Definitions.hex_d0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFramePullbackSections
import Definitions.hex_84.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticVarietyEmbedsComplex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Cardinal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open GlobalTheory GlobalTheory.FnEmb
namespace GlobalTheory.FnEmb
theorem _root_.solution (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K] :
    #K ≤ max #A ℵ₀ := by
  have := IsLocalization.isAlgebraic K (nonZeroDivisors A)
  exact Algebra.IsAlgebraic.cardinalMk_le_max A K
end GlobalTheory.FnEmb
