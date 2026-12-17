-- Prove2me | solution 1 for GlobalTheory.Mean4O.isClosed_below_algebraic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:03:15.067483+00:00
-- url     : https://prove2.me/submissions/2da92746-cfa3-4125-a131-9367af00d0b4

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_99.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointBelowAlgebraic
import Theorems.hex_5b.hex_6e.Thm_GlobalTheory_Mean4O_isIntegral_toAlgNumbers
import Theorems.hex_2d.hex_04.Thm_GlobalTheory_AugCot_map_surjective
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_db.hex_e4.Thm_GlobalTheory_LocLift_HasForm_of_comp
import Theorems.hex_92.hex_d8.Thm_GlobalTheory_UU_TorusCompat_of_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mean4O
namespace GlobalTheory.Mean4O
theorem _root_.solution (F : Type) [Field F] [NumberField F] (Y : Var F)
    (p : Sp Qb ⟶ Y.X) : IsClosed ({below p} : Set Y.X) := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (p ≫ Y.str)
  have hint : IsIntegralHom (p ≫ Y.str) := by
    rw [← hφ]
    exact IsIntegralHom.SpecMap_iff.2 (isIntegral_toAlgNumbers φ.hom)
  have hp : IsIntegralHom p := IsIntegralHom.of_comp p Y.str
  have hc : IsClosed ({IsLocalRing.closedPoint Qb} : Set (Sp Qb)) :=
    IsLocalRing.isClosed_singleton_closedPoint Qb
  have := p.isClosedMap _ hc
  exact (Set.image_singleton (f := ⇑p) (a := IsLocalRing.closedPoint Qb)) ▸ this
end GlobalTheory.Mean4O
