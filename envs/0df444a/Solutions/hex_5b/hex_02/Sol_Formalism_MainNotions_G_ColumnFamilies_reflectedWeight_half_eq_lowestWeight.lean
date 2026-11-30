-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.reflectedWeight_half_eq_lowestWeight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:04:59.599853+00:00
-- url     : https://prove2.me/submissions/8a4ba278-9079-4819-8467-35c93bb6a431

import Definitions.hex_c0.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ContragredientIrreducibleGeneratedByHighestWeigh
import Definitions.hex_41.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightEntriesBetweenExtremeHighest
import Definitions.hex_ed.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DeltaIntegralEnvelopingStable
import Definitions.hex_82.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DividedPowerReverseDividedPowerEqSelf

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
variable {n : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (mu : Fin n → ℤ) : reflectedWeight mu (n / 2) = lowWt mu := by
  funext c
  unfold reflectedWeight lowWt
  split_ifs with h
  · rfl
  · have h1 := Fin.val_rev c
    have h2 := c.2
    have : Fin.rev c = c := by
      apply Fin.ext
      omega
    rw [this]
end Formalism.MainNotions.G.ColumnFamilies
