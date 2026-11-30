-- Prove2me | solution 1 for GlobalTheory.ZH.SecCoord.cover_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:28:07.833351+00:00
-- url     : https://prove2.me/submissions/66419041-299b-4bc9-ab88-861e314ad10e

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_59.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInvertibleMatrixChangeOfSpanEqStatement
import Definitions.hex_81.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLineBundleSectionsOfUnimodularTuplesStatement
import Definitions.hex_cd.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsAffineOpenOfLocalSectionCombinationLocusStatement
import Definitions.hex_e4.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaModelCoordinatesLocalBasis
import Theorems.hex_83.hex_16.Thm_GlobalTheory_ZH_SecCoord_exists_pt
import Theorems.hex_2e.hex_af.Thm_GlobalTheory_ZH_SecCoord_exists_lift
import Theorems.hex_22.hex_66.Thm_GlobalTheory_ZH_SecCoord_crd_ne_zero
import Theorems.hex_4d.hex_bd.Thm_GlobalTheory_ZH_SecCoord_isUnit_map_valR
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_4b.hex_22.Thm_GlobalTheory_Points_exists_le_preimage_of_iSup_eq_top
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_T_isAffineOpen_of_local_sectionCombination_locus
import Theorems.hex_a7.hex_d8.Thm_GlobalTheory_ZH_CrdCalc_crd_exists
import Theorems.hex_47.hex_be.Thm_GlobalTheory_ZH_CrdCalc_crd_isUnit_iff
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.SecCoord
open GlobalTheory.Points Matrix
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω}
  {U₀ : M.Z.Opens} {EE : M.Lat S.J}
namespace GlobalTheory.ZH.SecCoord
theorem _root_.solution (Q : Clos ρ M U₀ EE) {W : M.Z.Opens} (hW : IsAffineOpen W)
    (m : ∀ l, Matrix S.J S.J Γ(M.Z, W ⊓ Q.W l)) (hu : ∀ l, ∃ m', m l * m' = 1)
    {L : LB Q.P.left} {T : S.J → L.Sec} (hle : ∀ i, nonzeroLocus (T i) ≤ Q.P.hom ⁻¹ᵁ W)
    (hT : ∀ l (K : Type) [Field K] (y : Sp K ⟶ (Q.P.hom ⁻¹ᵁ Q.W l).toScheme) (w : S.J → K),
        ⊤ ≤ (y ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι ≫ Q.P.hom) ⁻¹ᵁ W → Crd (Q.O1.pull (Q.P.hom ⁻¹ᵁ Q.W l).ι) (Q.σ l) y w →
        Crd L T (y ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι)
          ((m l).map (valR (y ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι ≫ Q.P.hom) (W ⊓ Q.W l)) *ᵥ w)) :
    Q.P.hom ⁻¹ᵁ W ≤ ⨆ i, nonzeroLocus (T i) ∧ ∀ i, IsAffineOpen (nonzeroLocus (T i)) := by
  have hσ : ∀ l, ⨆ i, nonzeroLocus (Q.σ l i) = ⊤ := fun l => by simpa using (Q.imm l).1
  refine ⟨fun p hp => ?_, fun i => ?_⟩
  · obtain ⟨K, _, y, -, hy⟩ := exists_pt p
    obtain ⟨l, hl⟩ := exists_le_preimage_of_iSup_eq_top (y ≫ Q.P.hom) Q.cover
    obtain ⟨y, rfl⟩ := exists_lift y (Q.P.hom ⁻¹ᵁ Q.W l) hl
    have h : ⊤ ≤ (y ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι ≫ Q.P.hom) ⁻¹ᵁ W := (hy _).2 hp
    obtain ⟨w, hw⟩ := CrdCalc.crd_exists (LB.isLB_pull Q.isLB _) (Q.σ l) y
    obtain ⟨m', hm'⟩ := hu l
    have h1 := isUnit_map_valR (y ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι ≫ Q.P.hom) (U := W ⊓ Q.W l)
      (fun z hz => ⟨h hz, hl hz⟩) hm'
    have h3 : (m l).map (valR (y ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι ≫ Q.P.hom) (W ⊓ Q.W l)) *ᵥ w ≠ 0 := fun e =>
      crd_ne_zero (hσ l) hw ((Matrix.mulVec_injective_of_isUnit h1) (e.trans (Matrix.mulVec_zero _).symm))
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h3
    exact TopologicalSpace.Opens.mem_iSup.2
      ⟨i, (hy _).1 ((CrdCalc.crd_isUnit_iff i (hT l K y w h hw)).1 (Ne.isUnit hi))⟩
  · have := Q.proper
    refine GlobalTheory.T.isAffineOpen_of_local_sectionCombination_locus Q.P.left M.Z Q.P.hom S.J _ W hW (hle i) fun z _ => ?_
    obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.1 (Q.cover.ge (Set.mem_univ z))
    refine ⟨Q.W l, _, Q.σ l, m l i, hl, Q.aff l, hσ l, fun k => ((Q.imm l).2 k trivial).1, fun K _ y w h hw => ?_⟩
    exact (CrdCalc.crd_isUnit_iff i (hT l K y w h hw)).symm.trans isUnit_iff_ne_zero
end GlobalTheory.ZH.SecCoord
