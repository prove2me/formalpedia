-- Prove2me | solution 1 for PositivityTheory.Xgn.DegreeMultiplicationNorm.finrank_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:16:47.264634+00:00
-- url     : https://prove2.me/submissions/27b2b76f-fe0d-4b5b-8ed9-120115336671

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_a1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsAbelianVariety
import Definitions.hex_98.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankSecPullSandwich
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_5e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHighTwistSectionNeZeroStatement
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_95.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPositiveDefiniteQuadraticFormEndomorphisms
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_e0.hex_d2.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_DegreeMultiplicationNorm
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_91.hex_9c.Thm_GlobalTheory_FiniteCover_chart_data
import Theorems.hex_f4.hex_a1.Thm_GlobalTheory_FiniteCover_toField_appLE
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.DegreeMultiplicationNorm
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw GlobalTheory.UU
open GlobalTheory.FiniteCover GlobalTheory.CechPic
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {X : Scheme.{0}}
namespace PositivityTheory.Xgn.DegreeMultiplicationNorm
theorem _root_.solution {X X' X'' : Scheme.{0}} [IsIntegral X] [IsIntegral X'] [IsIntegral X'']
    (ψ : X'' ⟶ X') (φ : X' ⟶ X) [IsFinite φ] [Flat φ] [Surjective φ] [IsFinite ψ] [Flat ψ] [Surjective ψ]
    {a b c : ℕ} (ha : ∀ x, φ.finrank x = a) (hb : ∀ x, ψ.finrank x = b) (hc : ∀ x, (ψ ≫ φ).finrank x = c) :
    c = b * a := by
  letI : Algebra X.functionField X'.functionField := (functionFieldMap φ).toAlgebra
  letI : Algebra X'.functionField X''.functionField := (functionFieldMap ψ).toAlgebra
  letI : Algebra X.functionField X''.functionField := (functionFieldMap (ψ ≫ φ)).toAlgebra
  have aff : ∀ (Z : Scheme.{0}) [IsIntegral Z], ∃ D : Z.Opens, IsAffineOpen D ∧ genericPoint Z ∈ D := by
    intro Z _
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint Z)) isOpen_univ
    exact ⟨U, hU, hxU⟩
  obtain ⟨D, hD, h⟩ := aff X
  obtain ⟨D', hD', h'⟩ := aff X'
  haveI : IsScalarTower X.functionField X'.functionField X''.functionField :=
    IsScalarTower.of_algebraMap_eq' (by
      haveI : Nonempty D := ⟨⟨_, h⟩⟩
      haveI := functionField_isFractionRing_of_isAffineOpen X D hD
      refine IsLocalization.ringHom_ext (nonZeroDivisors Γ(X, D)) (RingHom.ext fun r => ?_)
      have h1 := generic_mem_preimage φ h
      have h2 := generic_mem_preimage ψ h1
      have e1 := toField_appLE φ le_rfl h h1 r
      have e2 := toField_appLE ψ le_rfl h1 h2 ((φ.appLE D _ le_rfl).hom r)
      have e3 := toField_appLE (ψ ≫ φ) (V := ψ ⁻¹ᵁ φ ⁻¹ᵁ D) le_rfl h h2 r
      rw [← Scheme.Hom.appLE_comp_appLE ψ φ D (φ ⁻¹ᵁ D) _ le_rfl le_rfl] at e3
      exact e3.symm.trans (e2.trans (congrArg _ e1)))
  obtain ⟨x, hx⟩ := (chart_data φ (fun _ => rfl) hD h).1
  obtain ⟨y, hy⟩ := (chart_data ψ (fun _ => rfl) hD' h').1
  obtain ⟨z, hz⟩ := (chart_data (ψ ≫ φ) (fun _ => rfl) hD h).1
  rw [← hc z, ← hz, ← ha x, ← hx, ← hb y, ← hy, mul_comm, Module.finrank_mul_finrank]
end PositivityTheory.Xgn.DegreeMultiplicationNorm
