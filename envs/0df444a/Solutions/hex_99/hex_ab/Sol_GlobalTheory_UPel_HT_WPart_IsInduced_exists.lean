-- Prove2me | solution 1 for GlobalTheory.UPel.HT.WPart.IsInduced.exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:47:09.578768+00:00
-- url     : https://prove2.me/submissions/47be3033-f485-4b00-b2f9-e47ba9a6a447

import Mathlib
import Definitions.hex_c6.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRankOneIdem
import Definitions.hex_bb.hex_51.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_RangeOnLieUnitEOne
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_3f.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsCompletionAt
import Theorems.hex_98.hex_a4.Thm_GlobalTheory_UPel_HT_WPart_TowerInduced_exists
import Theorems.hex_9f.hex_6a.Thm_GlobalTheory_UPel_HT_WPart_IsInducedOf_exists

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
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {Ow : Type} [CommRing Ow] [Algebra ℤ_[p] Ow] {b : Base D Ow}
  {i₀ : Fin D.a} {πw : WProj D b i₀} {N : ℕ}
variable {T T' : Type} [CommRing T] [Algebra Ow T] [CommRing T'] [Algebra Ow T'] {σ : T →+* T'}
  {o : Obj b N (spMap (algebraMap Ow T))} {o' : Obj b N (spMap (algebraMap Ow T'))}
  {H : VarpiDivModule p Ow T} {H' : VarpiDivModule p Ow T'}
namespace GlobalTheory.UPel.HT.WPart
namespace IsInduced
theorem _root_.solution (w : WPart πw o H) (w' : WPart πw o' H') (m : ObjMap o' o (spMap σ)) :
    ∃ s : PDivGroup.SemiHom σ H'.G H.G, IsInduced w w' m s :=
  IsInducedOf.exists w w' m.cart
end IsInduced
end GlobalTheory.UPel.HT.WPart
