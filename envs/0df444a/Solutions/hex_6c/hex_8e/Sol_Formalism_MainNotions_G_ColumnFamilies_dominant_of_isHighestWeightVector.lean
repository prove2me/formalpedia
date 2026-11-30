-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.dominant_of_isHighestWeightVector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:37:43.043137+00:00
-- url     : https://prove2.me/submissions/69bc9836-6e55-4428-8209-1f8cf75fd3e5

import Definitions.hex_d9.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LowerSetTypesSpan
import Definitions.hex_f9.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleWordBasis
import Definitions.hex_bd.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GeneratedWeightLemmaOfReducibility
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_c1.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ContravariantOrthogonalityHolds
import Definitions.hex_7c.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorSelfAdjoint
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Theorems.hex_73.hex_e2.Thm_Formalism_MainNotions_G_GLWeightTheory_weight_condition_from_integral_form
import Theorems.hex_80.hex_92.Thm_Formalism_MainNotions_G_PolBridge_hwv_dominant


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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints
variable {R : Type} [Field R] [CharZero R] {N : ℕ} (LL : Letters (Fin N)) {n : ℕ} (S : Set (Fin N))
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (D : Formalism.BasicNotions.D7) (mu : Fin n → ℤ) (v : MvPolynomial (Fin N × Fin n) R)
    (hv : IsHWV (glOps R n LL S) mu v) : Dominant mu := by
  by_cases h0 : n = 0
  · subst h0
    intro a
    exact a.elim0
  · have : NeZero n := ⟨h0⟩
    exact Formalism.MainNotions.G.PolBridge.hwv_dominant D (weight_condition_from_integral_form D) LL S mu v hv
end Formalism.MainNotions.G.ColumnFamilies
