-- Prove2me | solution 1 for GlobalTheory.CM.PeriodModel.ontoAt_of_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:39:11.583721+00:00
-- url     : https://prove2.me/submissions/385d9203-afca-4044-ac4c-f3eef548fa0c

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_f1.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmEllipticCurveIntegersWithPeriodStatement
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_3a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsConjAction
import Definitions.hex_c0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EllPullExistsOAct
import Definitions.hex_49.hex_81.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EllMapCancelAndSabMapCancel
import Definitions.hex_83.hex_56.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmCurveHomFamilyToFibreAtPeriodStatement
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmFamilyExtendsOverDedekindDomainStatement
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmFamilyDescendsToNumberFieldStatement
import Definitions.hex_a8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueCmHermitianLatticeFormStatement
import Definitions.hex_05.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPatOfObj
import Definitions.hex_78.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PrincipalTripleExtendsOfCurveHomomorphismsStatement
import Definitions.hex_78.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPullbackStatement
import Definitions.hex_c5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPureVectorsPeriodsSpan
import Definitions.hex_1b.hex_58.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldPointOfCmPeriodLatticeStatement
import Definitions.hex_f3.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGoodReductionModelCmPeriodFibre
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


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
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.PeriodModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CM.PeriodModel
theorem _root_.solution {S S' : Scheme.{0}} {G' : Over S'} {G : Over S} [GrpObj G'] [GrpObj G] [IsCommMonObj G]
    {f : S' ⟶ S} {φ : G'.left ⟶ G.left} (hφ : IsGrpPullback G' G f φ) (t : Sp ℂ ⟶ S') {s : Sp ℂ ⟶ S}
    (hs : t ≫ f = s) {V : Type} [AddCommGroup V] [Module ℂ V] (e : V → (Over.mk s ⟶ G))
    (hadd : ∀ z w, e (z + w) = e z * e w) (honto : Function.Surjective e) {N : ℕ} (v : Fin N → V)
    (hv : ∀ z, ∃ c : Fin N → ℂ, z = ∑ j, c j • v j) {B : Over S'} (ψ : Fin N → (B ⟶ G'))
    (hψ : ∀ j (z : ℂ), ∃ x : Over.mk t ⟶ B, x.left ≫ (ψ j).left ≫ φ = (e (z • v j)).left) :
    OntoAt (B := fun _ => B) ψ t := by
  subst hs
  intro y
  obtain ⟨z, hz⟩ := honto (pushHom hφ (Over.mk t) y)
  obtain ⟨c, rfl⟩ := hv z
  choose x hx using hψ
  refine ⟨N, id, fun j => x j (c j), ?_⟩
  have hinj : Function.Injective (pushHom hφ (Over.mk t)) := fun a b h =>
    Over.OverMorphism.ext (hφ.1.hom_ext (congrArg (fun q => q.left) h) ((Over.w a).trans (Over.w b).symm))
  apply hinj
  let F : Multiplicative V →* (Over.mk (t ≫ f) ⟶ G) := MonoidHom.mk' (fun z => e z.toAdd) fun z w => hadd _ _
  have h1 : e (∑ j, c j • v j) = (List.ofFn fun j => e (c j • v j)).prod := by
    have := map_list_prod F (List.ofFn fun j => Multiplicative.ofAdd (c j • v j))
    rw [List.map_ofFn, List.prod_ofFn, ← ofAdd_sum] at this
    exact this
  rw [← hz, h1, map_list_prod, List.map_ofFn]
  congr 2
  funext j
  exact Over.OverMorphism.ext ((hx j (c j)).symm.trans (Category.assoc _ _ _).symm)
end GlobalTheory.CM.PeriodModel
