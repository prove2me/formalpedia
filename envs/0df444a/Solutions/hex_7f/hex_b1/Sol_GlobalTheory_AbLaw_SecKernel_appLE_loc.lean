-- Prove2me | solution 1 for GlobalTheory.AbLaw.SecKernel.appLE_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:48:02.437455+00:00
-- url     : https://prove2.me/submissions/a9538480-df91-49f2-bbce-48f89e89688e

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_9b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CoordOfHasWeight
import Definitions.hex_73.hex_81.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsKernelVector
import Definitions.hex_31.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_TrivBasicOpenOfTrivFibre
import Definitions.hex_d8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_VeryAmpleCompactQuasiSeparatedAffineCharts
import Definitions.hex_f8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ThreeTermComplexOfProjectiveCechModel
import Definitions.hex_0a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBHomologyFiniteOfAffineCover
import Definitions.hex_59.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProjByBaseChange
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_4d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CechLBExactAtOfDimLt
import Definitions.hex_fa.hex_96.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CechComplexAcyclicPrimitiveNontrivialAlgClosedStatement
import Definitions.hex_74.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPerfectFreeFiniteComplex
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.AbLaw.SecKernel
open GlobalTheory.KernelYoneda TensorProduct
variable {A : Type} [CommRing A] {X : Scheme.{0}}
namespace GlobalTheory.AbLaw.SecKernel
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] {X' X'' : Scheme.{0}} (π : X' ⟶ X)
    (f' : X' ⟶ Spec (CommRingCat.of R)) (π' : X'' ⟶ X) (f'' : X'' ⟶ Spec (CommRingCat.of S))
    (ψ : X'' ⟶ X') (h : R →+* S) (e₁ : ψ ≫ π = π')
    (e₂ : ψ ≫ f' = f'' ≫ Spec.map (CommRingCat.ofHom h))
    {a : ℕ} (V : X.Opens) (e : π' ⁻¹ᵁ V ≤ ψ ⁻¹ᵁ π ⁻¹ᵁ V) (u : Fin a → Γ(X, V)) (v : Fin a → R) :
    (ψ.appLE _ _ e).hom (loc π f' V u v) = loc π' f'' V u (h ∘ v) := by
  subst e₁
  rw [loc, map_sum]
  refine Finset.sum_congr rfl fun k _ => (map_mul _ _ _).trans (congrArg₂ (· * ·) (appLE_cst e₂ e _) ?_)
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE]
  exact congrArg (fun q => q.hom (u k)) (Scheme.Hom.appLE_comp_appLE ψ π V _ _ le_rfl e)
end GlobalTheory.AbLaw.SecKernel
