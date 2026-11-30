-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.contragredientLatticeFG_of_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:34:12.392677+00:00
-- url     : https://prove2.me/submissions/5b106e37-d9e9-4c67-a0ca-c4f48f6d4a42

import Definitions.hex_7f.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_NablaDualLatticeOfIrreducibleLowestGenerated
import Definitions.hex_78.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ContragredientLatticeFGOfIrreducible
import Theorems.hex_66.hex_ba.Thm_Formalism_MainNotions_G_ColumnFamilies_fg_of_integral_on_spanning_duals
import Theorems.hex_62.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_integral_dual_preserved_by_integralMonoid
import Theorems.hex_15.hex_e4.Thm_Formalism_MainNotions_G_ColumnFamilies_rationalMonoid_le_integralMonoid
import Theorems.hex_75.hex_b8.Thm_Formalism_MainNotions_G_GLWeightTheory_delta_integral_enveloping_stable
import Theorems.hex_1d.hex_af.Thm_Formalism_MainNotions_G_GLWeightTheory_irreducible_highest_weight_findim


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
theorem _root_.solution (hIrr : ContragredientIrreducibleGeneratedByHighestWeight) : DeltaFinitelyGenerated := by
  intro p _ O _ _ _ _ S n V _ _ _ _ E mu v v' hI hv' hnorm
  have hcz : CharZero (KK O) := charZero_of_injective_algebraMap (IsFractionRing.injective O (KK O))
  have hfd : FiniteDimensional (KK O) V := irreducible_highest_weight_findim hI
  have hI' := hIrr p O S n V E mu v v' hI hv'
  refine fg_of_integral_on_spanning_duals (Delta (O := O) E v) {φ | ∃ u ∈ Umon (dualOps E), φ = u v'} hI'.2.2.2 ?_
  rintro _ ⟨u, hu, rfl⟩ x hx
  refine integral_dual_preserved_by_integralMonoid E hI.1.2.2 (Delta (O := O) E v) (delta_integral_enveloping_stable E v) (rationalMonoid_le_integralMonoid _ hu) v' ?_ x hx
  intro y hy
  have : v' y ∈ v' '' (Delta (O := O) E v : Set V) := ⟨y, hy, rfl⟩
  rw [hnorm] at this
  exact this
end Formalism.MainNotions.G.ColumnFamilies
