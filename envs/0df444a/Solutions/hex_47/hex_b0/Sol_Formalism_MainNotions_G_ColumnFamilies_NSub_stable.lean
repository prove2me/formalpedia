-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.NSub_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:03:58.99818+00:00
-- url     : https://prove2.me/submissions/0d9c39c6-0982-4338-8843-fa01e5eee257

import Definitions.hex_de.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DualWeightVectorApplyEqZeroOfNeNeg
import Definitions.hex_ed.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DeltaIntegralEnvelopingStable
import Definitions.hex_7f.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_NablaDualLatticeOfIrreducibleLowestGenerated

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
theorem _root_.solution (E : GLOps n (KK O) V) (x0 : V) : UZStable (O := O) (dualOps E) (NSub (O := O) E x0) := by
  intro u hu ψ hψ
  have hψ' : ∀ u' ∈ UZmon (dualOps E), Oval O (u' ψ x0) := hψ
  show ∀ u' ∈ UZmon (dualOps E), Oval O (u' (u ψ) x0)
  intro u' hu'
  have hu2 : u ∈ UZmon (dualOps E) := Submonoid.subset_closure hu
  exact hψ' (u' * u) (Submonoid.mul_mem _ hu' hu2)
end Formalism.MainNotions.G.ColumnFamilies
