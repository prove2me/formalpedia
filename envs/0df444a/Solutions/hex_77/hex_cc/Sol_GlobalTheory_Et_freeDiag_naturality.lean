-- Prove2me | solution 1 for GlobalTheory.Et.freeDiag_naturality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:43:32.948113+00:00
-- url     : https://prove2.me/submissions/cd291cbb-b3bd-4fe0-ab90-a2c140d19d08

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistableAlt
import Definitions.hex_bc.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_YonedaAddNaturalityLeft
import Definitions.hex_6e.hex_80.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsGrothendieckAbelianPresheaf
import Definitions.hex_fd.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PreservesFiniteLimitsTensorLeftSheafify
import Theorems.hex_c1.hex_2f.Thm_GlobalTheory_Et_freeDiagPre_naturality

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory Enriched.FunctorCategory
open scoped MonoidalClosed
open GlobalTheory GlobalTheory.Et
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
attribute [instance] FlatCoef.preservesFiniteLimits_tensorRight
variable [FlatCoef R]
namespace GlobalTheory.Et
theorem _root_.solution {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (freeOn R).map f ≫ freeDiag R Y = freeDiag R X ≫ ((freeOn R).map f ⊗ₘ (freeOn R).map f) := by
  change (presheafToSheaf _ _).map _ ≫ (presheafToSheaf _ _).map (freeDiagPre R Y) ≫ _ =
    ((presheafToSheaf _ _).map (freeDiagPre R X) ≫ _) ≫ ((presheafToSheaf _ _).map _ ⊗ₘ (presheafToSheaf _ _).map _)
  rw [Category.assoc, Functor.OplaxMonoidal.δ_natural, ← Functor.map_comp_assoc, freeDiagPre_naturality,
    Functor.map_comp_assoc]
end GlobalTheory.Et
