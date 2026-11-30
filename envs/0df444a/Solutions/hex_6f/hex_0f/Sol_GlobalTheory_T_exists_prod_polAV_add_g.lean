-- Prove2me | solution 1 for GlobalTheory.T.exists_prod_polAV_add_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:24:50.631555+00:00
-- url     : https://prove2.me/submissions/0f7ff051-b62f-4d48-9811-bb7521ab44e4

import Mathlib
import Definitions.hex_01.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsProdPolAV
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_3f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsProdPolAVStatement
import Theorems.hex_79.hex_20.Thm_GlobalTheory_PolProd_exists_prod_polAV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Out.Laws → ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (P P' : Out.PolAV (Sp R)), ∃ (Q : Out.PolAV (Sp R)) (p : Q.A ⟶ P.A) (q : Q.A ⟶ P'.A), IsMonHom p ∧ IsMonHom q ∧ IsIso (lift p q) ∧ Q.g = P.g + P'.g := by
  first | exact @GlobalTheory.PolProd.exists_prod_polAV | exact GlobalTheory.PolProd.exists_prod_polAV | (intros; apply GlobalTheory.PolProd.exists_prod_polAV <;> assumption)
end _root_.GlobalTheory.T
