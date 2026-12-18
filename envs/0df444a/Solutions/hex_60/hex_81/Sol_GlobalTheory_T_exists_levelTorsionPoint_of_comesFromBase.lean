-- Prove2me | solution 1 for GlobalTheory.T.exists_levelTorsionPoint_of_comesFromBase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T02:41:49.862134+00:00
-- url     : https://prove2.me/submissions/cd652c1e-7220-476d-98c3-3b231019cc6e

import Mathlib
import Definitions.hex_42.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelTorsionPointOfComesFromBase
import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_1c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelTorsionPointOfComesFromBaseStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_30.hex_3e.Thm_GlobalTheory_DivSol_exists_qkPt_of_divFrom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D' : Datum H} {l : Geo.Tor.Level H} {c : Coeff l} (L : LowBase D' c) (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], GlobalTheory.Mum.Base R → ∀ (t : SAB H (Sp R)) (P : PELUnif (maximalIdeal R) t) (iw : L.W →+* R) {I : Type} [Fintype I] (s : I → R) (ε : I → LinearMap.BilinForm ℤ L.D.X) (e : P.D.toPre.X ≃ₗ[𝓞 E] L.D.X), (∀ k, ε k ∈ balForms H.bar L.D.X) → (∀ k, s k ≠ 0) → DivFrom L P.D.toPre P.oD iw s ε e → ∀ y : P.D.toPre.X, ∃ p₀ : QkPt P.D.toPre (FractionRing R) l.M', p₀.y = y := by
  first | exact @GlobalTheory.DivSol.exists_qkPt_of_divFrom | exact GlobalTheory.DivSol.exists_qkPt_of_divFrom | (intros; apply GlobalTheory.DivSol.exists_qkPt_of_divFrom <;> assumption)
end _root_.GlobalTheory.T
