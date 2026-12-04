-- Prove2me | solution 1 for P2M_GlobalTheory_PDivGroup_TorsionTower_torsionIso_hom___d5eddb79201e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:28:17.827285+00:00
-- url     : https://prove2.me/submissions/0bd9b8b5-bed9-44e7-aacd-ef20e9d34362

import Mathlib
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_1b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoOfBijectiveAffinePts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent)
open ReciprocityTheory.ChartRestriction.G.Semi (mulN)
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.PDivGroup GlobalTheory.PDivGroup.TorsionTower
open PDiv ReciprocityTheory.ChartRestriction.G.Semi
variable {p : ℕ} {O : Type} [CommRing O] {G : PDivGroup p O} {A : Over (Sp O)} [GrpObj A]
  (t : G.TorsionTower A)
namespace GlobalTheory.PDivGroup.TorsionTower
theorem _root_.solution (n : ℕ) :
    (t.torsionIso n).hom ≫ torsion.ι A (p ^ n) = t.y n :=
  t.toTorsion_ι n
end GlobalTheory.PDivGroup.TorsionTower
