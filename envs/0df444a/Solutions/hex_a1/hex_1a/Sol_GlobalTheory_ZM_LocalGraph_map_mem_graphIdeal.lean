-- Prove2me | solution 1 for GlobalTheory.ZM.LocalGraph.map_mem_graphIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:47:46.724874+00:00
-- url     : https://prove2.me/submissions/ac4b6f85-1e0b-41cd-850f-f032d30a4073

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_61.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjectiveRepresentationPullbackCoordinates
import Definitions.hex_ea.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapCompRingHomComp
import Definitions.hex_4a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SegreCoordinates
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsProjCoordRepresentationHomogeneousIdealFlaStatement
import Definitions.hex_54.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsoOfProjectiveCoordinateRepresentation
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionCoordinateVectorExistsLocallyStatement
import Definitions.hex_a2.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSchemeMapOfProjectiveCoordinatesStatement
import Definitions.hex_ac.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjProperRelAmpleOfProjectiveCoordinateRep
import Definitions.hex_cf.hex_18.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjRepGraphSegreCoordinatesFibreStatement
import Definitions.hex_49.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAwayProjectiveFormsThroughPoints
import Definitions.hex_13.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoFibreOfPullback
import Definitions.hex_d0.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFamilyHomNearGoodPrimeOfGraphs
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_2b.hex_03.Thm_GlobalTheory_ZM_SegreCoord_mem_graphIdeal
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_ZM_SegreCoord_spc
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.LocalGraph
open GlobalTheory.ZM.SegreCoord GlobalTheory.AbLaw.Segre
variable {R σ₁ σ₂ : Type} [CommRing R] [Finite σ₁] [Finite σ₂] {Z₁ Z₂ : Over (Sp R)}
  {I₁ : Ideal (MvPolynomial σ₁ R)} {I₂ : Ideal (MvPolynomial σ₂ R)} {M₁ : LB Z₁.left} {M₂ : LB Z₂.left}
  {th₁ : σ₁ → M₁.Sec} {th₂ : σ₂ → M₂.Sec}
namespace GlobalTheory.ZM.LocalGraph
theorem _root_.solution {P W : Scheme.{0}} {p : P ⟶ Z₁.left} {q : P ⟶ Z₂.left} (sq : IsPullback p q Z₁.hom Z₂.hom)
    {K : Type} [CommRing K] (x : R →+* K) (s : W ⟶ Sp K) (a₁ : W ⟶ Z₁.left) (a₂ : W ⟶ Z₂.left)
    (e₁ : a₁ ≫ Z₁.hom = s ≫ spMap x) (e₂ : a₂ ≫ Z₂.hom = s ≫ spMap x) {F : MvPolynomial (σ₁ × σ₂) R}
    (hF : F ∈ graphIdeal (p ≫ Z₁.hom) M₁ th₁ p M₂ th₂ q) :
    MvPolynomial.map x F ∈ graphIdeal s M₁ th₁ a₁ M₂ th₂ a₂ := by
  rw [mem_graphIdeal] at hF ⊢
  intro T _ β y a b hy ha hb
  rw [MvPolynomial.eval₂_map]
  refine hF T _ (y ≫ sq.lift a₁ a₂ (e₁.trans e₂.symm)) a b ?_ ?_ ?_
  · rw [Category.assoc, sq.lift_fst_assoc, e₁, ← Category.assoc, hy, spc]
  · rwa [Category.assoc, sq.lift_fst]
  · rwa [Category.assoc, sq.lift_snd]
end GlobalTheory.ZM.LocalGraph
