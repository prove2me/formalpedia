-- Prove2me | solution 1 for GlobalTheory.T.lieAlgebraSquaredLength_comp_pairing_hom
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T02:09:07.860883+00:00
-- url     : https://prove2.me/submissions/4c984cde-dd2c-48c6-b8f8-2b219815d138

import Mathlib
import Definitions.hex_d8.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieAlgebraSquaredLengthCompPairingHom
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_f5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieAlgebraSquaredLengthCompPairingHomStatement
import Theorems.hex_bc.hex_45.Thm_GlobalTheory_NormHom_lieNormSq_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
set_option maxHeartbeats 1000000
theorem solution : ThetaUnifAV → Out.Laws → ∀ (R : Type) [CommRing R] (P P' : Out.PolAV (Sp R)) (f : P.A ⟶ P'.A) (g : P.A ⟶ P.A) (v : epsR R ⟶ P.A) (a : R) (s : R →+* ℂ) (r r' : ℝ), IsMonHom f → IsMonHom g → LamEq P'.L f f P.L g (𝟙 P.A) → IsTangent v → IsLieComb ![a] ![v] (v ≫ g) → IsLieNormSq P v s r → IsLieNormSq P' (v ≫ f) s r' → r' = (s a).re * r := by
  first | exact @GlobalTheory.NormHom.lieNormSq_comp | (intros; apply GlobalTheory.NormHom.lieNormSq_comp <;> all_goals assumption)
