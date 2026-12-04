-- Prove2me | solution 1 for GlobalTheory.UPel.HT.WPart.IsInduced.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:51:54.957496+00:00
-- url     : https://prove2.me/submissions/bb48f395-88d0-42e5-b45f-85fc3e0d8dec

import Mathlib
import Definitions.hex_c6.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRankOneIdem
import Definitions.hex_bb.hex_51.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_RangeOnLieUnitEOne
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_3f.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsCompletionAt
import Theorems.hex_b5.hex_5b.Thm_GlobalTheory_UPel_HT_WPart_TowerInduced_unique
import Theorems.hex_96.hex_f9.Thm_GlobalTheory_UPel_HT_WPart_IsInducedOf_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique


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
theorem _root_.solution {w : WPart πw o H} {w' : WPart πw o' H'} {m : ObjMap o' o (spMap σ)}
    {s s' : PDivGroup.SemiHom σ H'.G H.G} (h : IsInduced w w' m s) (h' : IsInduced w w' m s') : s = s' :=
  IsInducedOf.unique h h'
end IsInduced
end GlobalTheory.UPel.HT.WPart
