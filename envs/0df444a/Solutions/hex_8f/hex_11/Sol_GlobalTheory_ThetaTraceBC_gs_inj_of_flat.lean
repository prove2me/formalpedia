-- Prove2me | solution 1 for GlobalTheory.ThetaTraceBC.gs_inj_of_flat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:54:30.166504+00:00
-- url     : https://prove2.me/submissions/10cc45f2-5f82-4da3-88db-133011e0db88

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_52.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaTraceBaseChangeIff
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
open GlobalTheory GlobalTheory.ThetaTraceBC
theorem solution {X Z : Scheme.{0}} (r : Z ⟶ X) [Flat r] (z : Z) (U : X.Opens) (h : r z ∈ U) {a b : Γ(X, U)}
    (e : gs r z U a = gs r z U b) : gs (𝟙 X) (r z) U a = gs (𝟙 X) (r z) U b := by
  rw [gs_stalkMap r z U h, gs_stalkMap r z U h] at e
  let _ := (r.stalkMap z).hom.toAlgebra
  have : Module.Flat (X.presheaf.stalk (r z)) (Z.presheaf.stalk z) := Flat.stalkMap r z
  have : IsLocalHom (algebraMap (X.presheaf.stalk (r z)) (Z.presheaf.stalk z)) :=
    inferInstanceAs (IsLocalHom (r.stalkMap z).hom)
  have : Module.FaithfullyFlat (X.presheaf.stalk (r z)) (Z.presheaf.stalk z) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact FaithfulSMul.algebraMap_injective (X.presheaf.stalk (r z)) (Z.presheaf.stalk z) e
