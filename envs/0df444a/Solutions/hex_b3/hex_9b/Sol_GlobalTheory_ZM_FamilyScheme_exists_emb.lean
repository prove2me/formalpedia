-- Prove2me | solution 1 for GlobalTheory.ZM.FamilyScheme.exists_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:00:06.45949+00:00
-- url     : https://prove2.me/submissions/176489da-cdbb-40ef-92ec-35e667c78720

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_61.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjectiveRepresentationPullbackCoordinates
import Definitions.hex_5b.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLocalMultiplicationPullbackThetaEmbeddingI
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_ea.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapCompRingHomComp
import Definitions.hex_91.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFlatProjectiveThroughPointsGoodFibresStatement
import Definitions.hex_98.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothAndGeomConnectedOfVeryDense
import Definitions.hex_0b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffineStatement
import Definitions.hex_37.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionSectionCoordsThetaTimesRootsStatement
import Definitions.hex_60.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLocalMultiplicationPullbackThetaEmbeddingStatement
import Definitions.hex_9a.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EmbeddedAbelianVarietyCutOutByTorsionFormsStatement
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasThStatement
import Definitions.hex_f4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaSchemeSectionsGoodFibres
import Theorems.hex_f4.hex_6f.Thm_GlobalTheory_ZM_FamilyScheme_spMap_id
import Theorems.hex_06.hex_7c.Thm_GlobalTheory_ZM_FamilyScheme_exists_retraction
import Theorems.hex_38.hex_59.Thm_GlobalTheory_ZM_FamilyScheme_projRep_congr
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_7e.hex_7f.Thm_GlobalTheory_T_exists_local_multiplicationPullback_theta_embedding
import Theorems.hex_4d.hex_de.Thm_GlobalTheory_T_thetaEmbeddingSections_baseChange_affine
import Theorems.hex_57.hex_c1.Thm_GlobalTheory_ZM_CoordChart_spMap_comp
import Theorems.hex_56.hex_90.Thm_GlobalTheory_ZM_EmbedLocal_isPullback_whisker
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_ZM_RepBC_projRep_baseChange
import Theorems.hex_7c.hex_d5.Thm_GlobalTheory_ZM_ideals_homogeneous
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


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
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.FamilyScheme
namespace GlobalTheory.ZM.FamilyScheme
theorem _root_.solution (l1 : Out.Laws) (l2 : Out.Laws2) {o : Type} [CommRing o] {g N' : ℕ} {J : Type} {b : TBase o (N' ^ 2)}
    {K : Type} [Field K] {s : Sp K ⟶ Sp o} (t : TObj g (N' ^ 2) J b s) (m : ℕ) (v : Ix g (N' ^ 2) → K)
    (hm : m ^ 2 ∣ N') (h2 : 2 ≤ m) (hth : t.HasTh (𝟙 _) v) :
    ∃ σ, t.Emb m (Over.mk (𝟙 _)) σ ∧
      ProjRep (idealOf (fst (Over.mk (𝟙 (Sp K))) t.A).left _ σ (𝟙 _)) (fst (Over.mk (𝟙 (Sp K))) t.A).left _ σ := by
  obtain ⟨R', _, φ, σ, hφ, hp, hE, hP⟩ := GlobalTheory.T.exists_local_multiplicationPullback_theta_embedding l1 l2 o g N' J b _ s t m K (𝟙 _) v hm h2 hth
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)
  obtain ⟨ψ, hψ⟩ := exists_retraction φ hφ _ hp
  let h : Over.mk (𝟙 (Sp K)) ⟶ Over.mk (spMap φ ≫ 𝟙 (Sp K)) := Over.homMk (spMap ψ) (by
    show spMap ψ ≫ spMap φ ≫ 𝟙 _ = 𝟙 _
    rw [Category.comp_id, ← spMap_comp, hψ, spMap_id])
  obtain ⟨σ', hE', hc⟩ := GlobalTheory.T.thetaEmbeddingSections_baseChange_affine l2 o g N' J b _ s t m _ _ h σ
    (inferInstanceAs (IsAffine (Spec _))) (inferInstanceAs (IsAffine (Spec _))) hE
  refine ⟨σ', hE', ?_⟩
  obtain ⟨th', hP', hc'⟩ := RepBC.projRep_baseChange R' K _ ψ _ _ _ _ _ (h ▷ t.A).left _ σ hP
    (EmbedLocal.isPullback_whisker t.A h)
  exact ideals_homogeneous.2.2 K _ _ _ _ _ σ' (projRep_congr (LB.isLB_linComb t.isLB _ _) hP'
    fun T _ y w => (hc T y w).trans (hc' T y w).symm)
end GlobalTheory.ZM.FamilyScheme
