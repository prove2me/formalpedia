-- Prove2me | solution 1 for GlobalTheory.UPel.HT.WPart.TowerInduced.exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:13:17.412279+00:00
-- url     : https://prove2.me/submissions/dfb16883-c5a2-4b4a-ac95-f9402490034d

import Mathlib
import Definitions.hex_c6.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRankOneIdem
import Definitions.hex_bb.hex_51.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_RangeOnLieUnitEOne
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_3f.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsCompletionAt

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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField TensorProduct
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.WPart
open GlobalTheory.UPel.HT GlobalTheory.VDiv GlobalTheory.VDefo GlobalTheory.MoritaHT GlobalTheory.IwLevel GlobalTheory.DrinLev.HT IsLocalRing
variable {p : ℕ} [Fact p.Prime]
variable {D : Datum p} {Ow : Type} [CommRing Ow] [Algebra ℤ_[p] Ow] {b : Base D Ow} {i₀ : Fin D.a}
variable {πw : WProj D b i₀} {T T' : Type} [CommRing T] [Algebra Ow T] [CommRing T'] [Algebra Ow T']
  {σ : T →+* T'}
namespace GlobalTheory.UPel.HT.WPart
namespace TowerInduced
theorem _root_.solution {G : PDivGroup p T} {G' : PDivGroup p T'} {A : Over (Sp T)} [GrpObj A]
    {A' : Over (Sp T')} [GrpObj A'] (t : G.TorsionTower A) (t' : G'.TorsionTower A') {φ : A'.left ⟶ A.left}
    (h : IsGrpPullback A' A (spMap σ) φ) : ∃ u : PDivGroup.SemiHom σ G' G, TowerInduced t t' φ u :=
  ⟨_, t'.semiOf_y t (GlobalTheory.PDiv.grpMor_of_isGrpPullback h)⟩
end TowerInduced
end GlobalTheory.UPel.HT.WPart
