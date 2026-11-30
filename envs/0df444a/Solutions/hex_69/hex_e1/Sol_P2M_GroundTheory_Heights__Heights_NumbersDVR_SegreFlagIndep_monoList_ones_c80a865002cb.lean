-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_monoList_ones_c80a865002cb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:19:25.089335+00:00
-- url     : https://prove2.me/submissions/467b1b9a-a748-430c-abe9-afa568a3cca2

import Mathlib
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_ba.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SegreFlagIndepHomogeneousImpliesGeneral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep
variable {K : Type}
namespace GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep
theorem _root_.solution {n : ℕ} (Y : Fin n → K → ℤ) :
    monoList Y (∑ j : Fin n, Finsupp.single j 1) = List.ofFn Y := by
  classical
  rw [List.ofFn_eq_map]
  unfold monoList
  have : ∀ s : Fin n, (∑ j : Fin n, Finsupp.single j 1) s = 1 := by
    intro s
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  simp only [this, List.replicate_one]
  induction List.finRange n with
  | nil => rfl
  | cons a l ih => simp [ih]
end GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep
