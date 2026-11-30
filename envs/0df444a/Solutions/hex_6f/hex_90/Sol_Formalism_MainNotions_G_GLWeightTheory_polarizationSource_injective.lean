-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.polarizationSource_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:17:35.304083+00:00
-- url     : https://prove2.me/submissions/dedaaf07-46a5-4ae0-a8e6-543a3bfc3e92

import Definitions.hex_23.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolarizationDividedPowerSumSucc
import Definitions.hex_bb.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DescendingProdEqFactorialChoose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {n : ℕ}
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (LL : Letters ι) (a b : Fin n) : Function.Injective (polarizationSource LL a b) := by
  intro l l' h
  have h1 : ∀ l₀, (polarizationSource LL a b l₀).1 = l₀ := fun l₀ => by
    unfold polarizationSource; split_ifs <;> rfl
  rw [← h1 l, h, h1 l']
end Formalism.MainNotions.G.GLWeightTheory
