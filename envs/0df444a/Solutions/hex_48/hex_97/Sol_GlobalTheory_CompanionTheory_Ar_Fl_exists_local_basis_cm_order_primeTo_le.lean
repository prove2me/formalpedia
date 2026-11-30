-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.exists_local_basis_cm_order.primeTo_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:48:43.975667+00:00
-- url     : https://prove2.me/submissions/cb01be18-2134-4d94-aa79-be06997a3636

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_9a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegersOfCmFieldConjStructure
import Definitions.hex_1e.hex_ea.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DOkBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.exists_local_basis_cm_order
variable (R : Type) [CommRing R] [IsDomain R] [CharZero R] (ℓ : ℕ) (hℓ : ℓ.Prime)
namespace GlobalTheory.CompanionTheory.Ar.Fl.exists_local_basis_cm_order
theorem _root_.solution : primeTo R ℓ hℓ ≤ nonZeroDivisors R := by
  rintro _ ⟨n, hn, rfl⟩
  refine mem_nonZeroDivisors_of_ne_zero ?_
  have : n ≠ 0 := by rintro rfl; exact hn (dvd_zero _)
  exact_mod_cast this
end GlobalTheory.CompanionTheory.Ar.Fl.exists_local_basis_cm_order
