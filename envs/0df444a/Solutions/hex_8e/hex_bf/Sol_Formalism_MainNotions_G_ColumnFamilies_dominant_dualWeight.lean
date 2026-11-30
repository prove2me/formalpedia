-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.dominant_dualWeight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:04:41.400163+00:00
-- url     : https://prove2.me/submissions/a7c0d7d8-f8b5-4fa1-8e39-2bada1b83bcc

import Definitions.hex_de.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DualWeightVectorApplyEqZeroOfNeNeg
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_82.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_HighestWeightSpaceEqSpanHighestWeightVector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution {mu : Fin n → ℤ} (h : Dominant mu) : Dominant (dualWt mu) := by
  have h' : Antitone mu := h
  intro a b hab
  show -mu (Fin.rev b) ≤ -mu (Fin.rev a)
  exact neg_le_neg (h' (Fin.rev_le_rev.2 hab))
end Formalism.MainNotions.G.ColumnFamilies
