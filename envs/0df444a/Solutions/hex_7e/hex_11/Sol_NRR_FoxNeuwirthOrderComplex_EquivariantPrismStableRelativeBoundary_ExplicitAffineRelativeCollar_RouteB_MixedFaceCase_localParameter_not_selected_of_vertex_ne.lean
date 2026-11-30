-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.MixedFaceCase.localParameter_not_selected_of_vertex_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:48:31.898292+00:00
-- url     : https://prove2.me/submissions/49a01a57-3208-47ea-9959-6863a8f4aca5

import Definitions.hex_72.hex_67.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBSelectedVectorBlock
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Logic.Equiv.Set
import Definitions.hex_14.hex_3c.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBCanonicalCoordinateSplit
import Theorems.hex_e7.hex_7d.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityNonzero_localParameter_injective
import Theorems.hex_31.hex_af.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_localParameter_injective


set_option autoImplicit true
open NRR
open FoxNeuwirthOrderComplex
open MeasureTheory
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
open Parameters
open RelativeGenericity
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.MixedFaceCase
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.MixedFaceCase
theorem _root_.solution
    (κ : MixedFaceCase hp C)
    (i : Fin (p + 1)) (hi : i ≠ κ.retained) (j : Fin p)
    (hmovable : ¬ IsFrozenParameter hp C (localParameter hp C κ.cell i j)) :
    ¬ κ.IsSelectedVectorParameter hp C
      (⟨localParameter hp C κ.cell i j, hmovable⟩ : MovableParameter hp C) := by
  rintro ⟨k, hk⟩
  have hval :
      localParameter hp C κ.cell κ.retained k =
        localParameter hp C κ.cell i j := by
    exact congrArg Subtype.val hk
  have hpair := localParameter_injective hp C κ.cell
    (show (fun z : Fin (p + 1) × Fin p =>
      localParameter hp C κ.cell z.1 z.2) (κ.retained, k) =
      (fun z : Fin (p + 1) × Fin p =>
        localParameter hp C κ.cell z.1 z.2) (i, j) from hval)
  exact hi (congrArg Prod.fst hpair).symm
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.MixedFaceCase
