-- Prove2me | solution 1 for GlobalTheory.UPel.HT.WPart.IsInducedOf.exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:38:30.372592+00:00
-- url     : https://prove2.me/submissions/2ba41350-d469-44a5-b07f-d037f8041e3b

import Mathlib
import Definitions.hex_c6.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRankOneIdem
import Definitions.hex_bb.hex_51.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_RangeOnLieUnitEOne
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_3f.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsCompletionAt
import Theorems.hex_98.hex_a4.Thm_GlobalTheory_UPel_HT_WPart_TowerInduced_exists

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
variable {A : Over (Sp T)} [GrpObj A] [IsCommMonObj A] {A' : Over (Sp T')} [GrpObj A'] [IsCommMonObj A']
  {a : Out.RingAct A D.O} {a' : Out.RingAct A' D.O} {H : VarpiDivModule p Ow T} {H' : VarpiDivModule p Ow T'}
namespace GlobalTheory.UPel.HT.WPart
namespace IsInducedOf
theorem _root_.solution (w : WPartOf πw A a H) (w' : WPartOf πw A' a' H') {φ : A'.left ⟶ A.left}
    (h : IsGrpPullback A' A (spMap σ) φ) : ∃ s : PDivGroup.SemiHom σ H'.G H.G, IsInducedOf w w' φ s := by
  obtain ⟨u, hu⟩ := TowerInduced.exists w.t w'.t h
  exact ⟨_, u, hu, rfl⟩
end IsInducedOf
end GlobalTheory.UPel.HT.WPart
