-- Prove2me | solution 1 for CoverDenseAlt.isAmpleLB_desc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:03:04.758168+00:00
-- url     : https://prove2.me/submissions/036e6a64-a8e2-49de-8f5e-dc263e374864

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_a2.hex_1c.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_ExistsSecOfFlatPull
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOpenNonzeroLocusOfUniversallyClosed
import Definitions.hex_e5.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineHomOfFlatQuotientOfAffineKernel
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_f2.hex_2e.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_IsPrincipalIffOfBaseChange
import Theorems.hex_c2.hex_e7.Thm_CoverDenseAlt_exists_sec_of_flat_pull
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_da.hex_41.Thm_GlobalTheory_Cartier_nonzeroLocus_secPull
import Theorems.hex_19.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_isLB
import Theorems.hex_21.hex_9d.Thm_GlobalTheory_IsAmpleLB_isAffineOpen_nonzeroLocus
import Theorems.hex_78.hex_b3.Thm_GlobalTheory_exists_sec_nonzeroLocus_eq_of_lbIso
import Theorems.hex_63.hex_7e.Thm_GlobalTheory_isAffineOpen_nonzeroLocus
import Theorems.hex_e7.hex_5f.Thm_GlobalTheory_isAffine_of_isPullback_of_flat_surjective
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_97.hex_b0.Thm_GlobalTheory_lbIso_lbPow_pull
import Theorems.hex_1c.hex_a8.Thm_GlobalTheory_nonzeroLocus_secPull
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open CoverDenseAlt
namespace CoverDenseAlt
theorem _root_.solution {K K' : Type} [Field K] [Field K'] (e : K →+* K') {X X' : Scheme.{0}} (p : X ⟶ Sp K)
    (p' : X' ⟶ Sp K') (φ : X' ⟶ X) (H : IsPullback φ p' p (spMap e)) [IsProper p] (L : LB X) (hL : L.IsLB)
    (h : GlobalTheory.IsAmpleLB (L.pull φ)) : GlobalTheory.IsAmpleLB L := by
  letI := e.toAlgebra
  have hp' : IsProper p' := MorphismProperty.of_isPullback (P := @IsProper) H inferInstance
  have hc : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have hs : X.IsSeparated := ⟨by rw [← terminal.comp_from p]; infer_instance⟩
  have hfl : Flat (spMap e) := inferInstance
  have hsu : Surjective (spMap e) := inferInstance
  have hφ : Surjective φ := MorphismProperty.of_isPullback (P := @Surjective) H.flip hsu
  refine ⟨hL, hc, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := φ.surjective x
  obtain ⟨n, hn, s', hs', -⟩ := h.exists_affine y
  have hM := GlobalTheory.isLB_lbPow hL n
  have hM' := GlobalTheory.isLB_lbPow h.isLB n
  have hP := LB.isLB_pull hM φ
  have iso := GlobalTheory.lbIso_lbPow_pull hL φ n
  obtain ⟨s₁, e₁⟩ := GlobalTheory.exists_sec_nonzeroLocus_eq_of_lbIso hP hM' iso.symm s'
  obtain ⟨σ, hσ⟩ := exists_sec_of_flat_pull p p' φ H (fun U W hU hW => hU.inf hW) _ hM s₁ y (e₁.ge hs')
  refine ⟨n, hn, σ, hσ, ?_⟩
  obtain ⟨s₂, e₂⟩ := GlobalTheory.exists_sec_nonzeroLocus_eq_of_lbIso hM' hP iso (GlobalTheory.secPull σ φ)
  have ha := h.isAffineOpen_nonzeroLocus p' hn s₂
  rw [e₂, GlobalTheory.nonzeroLocus_secPull] at ha
  have : IsAffine (φ ⁻¹ᵁ Out.nonzeroLocus σ) := ha
  exact GlobalTheory.isAffine_of_isPullback_of_flat_surjective
    ((isPullback_morphismRestrict φ (Out.nonzeroLocus σ)).paste_vert H)
end CoverDenseAlt
