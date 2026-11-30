-- Prove2me | solution 1 for GlobalTheory.Et.pull_cup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:59:27.52206+00:00
-- url     : https://prove2.me/submissions/d97259af-a3c9-4e5e-a902-a9ad35da2341

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistableAlt
import Definitions.hex_bc.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_YonedaAddNaturalityLeft
import Definitions.hex_6e.hex_80.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsGrothendieckAbelianPresheaf
import Definitions.hex_fd.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PreservesFiniteLimitsTensorLeftSheafify
import Theorems.hex_0c.hex_19.Thm_GlobalTheory_Et_pull_cupN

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
theorem _root_.solution {X Y : Scheme.{0}} (f : X ⟶ Y) (i j : ℕ) (a : H R i Y) (b : H R j Y) :
    pull R (i + j) f (cup R Y i j a b) = cup R X i j (pull R i f a) (pull R j f b) :=
  pull_cupN R f i j (i + j) rfl a b
end GlobalTheory.Et
