-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.lowest_weight_extremal_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:44:44.637273+00:00
-- url     : https://prove2.me/submissions/b292eb7b-2ecd-4d06-8145-09af88694101

import Definitions.hex_c0.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ContragredientIrreducibleGeneratedByHighestWeigh
import Definitions.hex_41.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightEntriesBetweenExtremeHighest
import Definitions.hex_ed.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DeltaIntegralEnvelopingStable
import Definitions.hex_82.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DividedPowerReverseDividedPowerEqSelf
import Theorems.hex_5b.hex_02.Thm_Formalism_MainNotions_G_ColumnFamilies_reflectedWeight_half_eq_lowestWeight
import Theorems.hex_b2.hex_9a.Thm_Formalism_MainNotions_G_ColumnFamilies_exists_integral_reflected_weight_vector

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
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution : LowestWeightExtremalVector := by
  intro p _ O _ _ _ _ _S n V _ _ _ _ E mu v hI
  have : CharZero (KK O) := charZero_of_injective_algebraMap (IsFractionRing.injective O (KK O))
  obtain ⟨y, hyD, hyw, _, u, hu, huy⟩ := exists_integral_reflected_weight_vector (O := O) hI (n / 2) (by omega)
  rw [reflectedWeight_half_eq_lowestWeight] at hyw
  exact ⟨y, hyD, hyw, u, hu, huy⟩
end Formalism.MainNotions.G.ColumnFamilies
