-- Prove2me | solution 1 for GlobalTheory.ZM.ThetaFam.smooth_genericFibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:34:49.585569+00:00
-- url     : https://prove2.me/submissions/58a5bc80-995c-47df-9c85-9a9a374043ba

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_b9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaClosureComponentTrdegGeStatement
import Definitions.hex_1b.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothGenericFibreOfIndependentAndTangentBoundStatement
import Definitions.hex_8b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothGenericFibreOfAffineOpensStatement
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_b6.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteTypeOfIsQProjOverAffineOpen
import Theorems.hex_a1.hex_ce.Thm_GlobalTheory_ZM_finiteType_of_isQProjOver_affineOpen
import Theorems.hex_14.hex_58.Thm_GlobalTheory_T_smooth_genericFibre_of_affine_opens
import Theorems.hex_1b.hex_11.Thm_GlobalTheory_T_smooth_genericFibre_of_independent_and_tangent_bound
import Theorems.hex_3d.hex_78.Thm_GlobalTheory_T_thetaClosure_component_trdeg_ge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.ZM
namespace GlobalTheory.ZM
namespace ThetaFam
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (g n N' : ℕ) (J : Type) (Mat : J → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) (κ : ℕ) (w w' : J) (o : Type) [CommRing o] (b : TBase o (N' ^ 2)) (em : o →+* ℂ) (C : TObj g (N' ^ 2) J b (spMap em) → Prop) (d : ℕ) (F : ThetaFam n em C), ArBase em → GoodClass em C Mat κ w w' d → (∀ (R : Type) [CommRing R] [Algebra o R] [Algebra o ℂ] [Algebra R ℂ] [IsScalarTower o R ℂ] (x : Sp R ⟶ F.MM), IsOpenImmersion x → x ≫ F.s = spMap (algebraMap o R) → algebraMap o ℂ = em → Module.finrank ℂ (Derivation o R ℂ) ≤ d) → SmoothOfRelativeDimension d (pullback.snd F.s (spMap (algebraMap o (FractionRing o)))) := by
  intro h1 h2 g n N' J Mat κ w w' o _ b em C d F hb hC ht
  have : IsDedekindDomain o := hb.1
  refine GlobalTheory.T.smooth_genericFibre_of_affine_opens o F.MM F.s d fun R _ _ x hx hxs => ?_
  exact GlobalTheory.T.smooth_genericFibre_of_independent_and_tangent_bound o em R d hb.2.2 (finiteType_of_isQProjOver_affineOpen F.qproj R x hxs)
    (GlobalTheory.T.thetaClosure_component_trdeg_ge h1 h2 n g N' J Mat κ w w' o b em C d F hb hC R x hx hxs)
    (fun he => ht R x hx hxs he)
end ThetaFam
end GlobalTheory.ZM
