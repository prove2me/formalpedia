-- Prove2me | solution 1 for GlobalTheory.DblHeightHerm.continuous_integrable_hgt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:02:40.075802+00:00
-- url     : https://prove2.me/submissions/ea14f059-0ffe-4773-8f5b-ff926208a6eb

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_e4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEmbeddingStabilizers
import Definitions.hex_71.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingHeightFunctionContinuous
import Theorems.hex_c9.hex_0b.Thm_GlobalTheory_DblHeightHerm_conv_adelic
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_5f.hex_f0.Thm_GlobalTheory_AdelicU_matHom_injective
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_3b.hex_6d.Thm_GlobalTheory_DblHeightInt_conv_adelic
import Theorems.hex_16.hex_c1.Thm_GlobalTheory_DblHeightInt_isStab_iff
import Theorems.hex_3d.hex_d7.Thm_GlobalTheory_DblIwasawa_arch
import Theorems.hex_08.hex_72.Thm_GlobalTheory_DblIwasawa_transpose_dblGram
import Theorems.hex_eb.hex_fa.Thm_GlobalTheory_Doubling_HasIwasawa_arch
import Theorems.hex_44.hex_df.Thm_GlobalTheory_Doubling_mem_KAd
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_3f.hex_2b.Thm_GlobalTheory_KBridge_ofGAd_mem_stabK
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4e.hex_b2.Thm_GlobalTheory_StabHaar_isStab_stabK
import Theorems.hex_89.hex_6a.Thm_GlobalTheory_T_stabilizer_commutes_majorant
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_3a.hex_13.Thm_GlobalTheory_UnitaryVol_det_ne_zero_of_isCartan
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_8b.hex_00.Thm_GlobalTheory_WeylGL_cartan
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
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.ThK.ConeEuler
noncomputable section
open GlobalTheory GlobalTheory.DblHeightHerm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.DblHeightHerm
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n r s' : ℕ) (X : Spc F E n), B.IsGood σ → X.IsHerm σ B r s' →
    ∀ (X₂ : Spc F E (n + n)) (i : UA σ X.J × UA σ X.J →* UA σ X₂.J) (K₂ : Subgroup (UA σ X₂.J)), IsDbl B X X₂ i K₂ →
    Continuous (fun g : UA σ X.J => hgtOf finSumFinEquiv (UG (cA σ) (incM F X₂.J)).subtype (absE F E) K₂ (i (g, 1))) ∧
    ∃ R : ℝ, ∀ μ : Measure (UA σ X.J), μ.IsHaarMeasure → ∀ t : ℝ, R < t →
      Integrable (fun g : UA σ X.J => ((hgtOf finSumFinEquiv (UG (cA σ) (incM F X₂.J)).subtype (absE F E) K₂ (i (g, 1)) : ℝ≥0) : ℝ) ^ t) μ := by
  intro F E _ _ _ _ _ σ B n r s' X hB hX X₂ i K₂ hD
  have hcm := hB.cm
  haveI : Submodule.IsLattice E X.L := hX.lat
  have hJt : IsHermND σ X.Jᵀ := ⟨fun i j => hX.herm j i, by
    rw [Matrix.det_transpose]
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    intro hz
    apply GlobalTheory.UnitaryVol.det_ne_zero_of_isCartan (hX.cartan w)
    rw [show X.J.map (B.emb w).1 = ((B.emb w).1).mapMatrix X.J from rfl, ← RingHom.map_det, hz, map_zero]⟩
  have hQ : X₂.Jᵀ = dblGram finSumFinEquiv X.Jᵀ := by
    rw [← GlobalTheory.DblIwasawa.transpose_dblGram, hD.gram]
  obtain ⟨a, hmaj, harch⟩ := GlobalTheory.DblIwasawa.arch hcm B X.J X.θ hX.herm hX.cartan hQ
  have harch' : ∀ (w : InfinitePlace F) (k : GArch σ X₂.Jᵀ w), k ∈ KArch σ X₂.Jᵀ w (Formalism.UG.bc (compInf F E w) a) ↔
      Commute ((matHom w.Completion σ X₂.Jᵀ k).1.map (infEmb (B.emb w))) (X₂.θ w) := fun w k => by
    rw [harch, ← hD.maj]
  have hL₃ : X₂.L = sumLat finSumFinEquiv X.L X.L := hD.lat
  have hL₂' : X₂.L.IsLattice E := by rw [hL₃]; infer_instance
  have key : ∀ g : GAd σ X₂.Jᵀ, GlobalTheory.IwLine.ofGAd σ X₂.J g ∈ GlobalTheory.StabHaar.stabK (σ := σ) B X₂ ↔
      g ∈ KAd σ X₂.Jᵀ X.L a := by
    intro g
    rw [mem_KAd]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := GlobalTheory.T.stabilizer_commutes_majorant F E σ B (n + n) X₂ hL₂' g h
      refine ⟨fun v => ?_, fun w => (harch' w _).2 (h1 w)⟩
      have := h2 v; rwa [hL₃] at this
    · rintro ⟨h2, h1⟩
      refine GlobalTheory.KBridge.ofGAd_mem_stabK F E σ B (n + n) X₂ hL₂' g (fun w => (harch' w _).1 (h1 w)) (fun v => ?_)
      rw [hL₃]; exact h2 v
  have hH : HR (AF F) σ X.Jᵀ = UG (cA σ) (incM F X.J) := (GlobalTheory.IwLine.UG_eq_HR σ _).symm
  have hG : HR (AF F) σ X₂.Jᵀ = UG (cA σ) (incM F X₂.J) := (GlobalTheory.IwLine.UG_eq_HR σ _).symm
  have hC := conv_adelic hcm hJt hQ X.L hmaj
  generalize hS : SetLike.coe ((KAd σ X₂.Jᵀ X.L a).map (matHom (AF F) σ X₂.Jᵀ)) = S at hC
  rw [hH, hG] at hC
  refine hC i hD.emb K₂ (fun g => ?_) hD.iwa
  have hg : g.1 ∈ HR (AF F) σ X₂.Jᵀ := hG.ge g.2
  rw [← hS]
  refine ((GlobalTheory.DblHeightInt.isStab_iff hD.stab g.1 g.2).trans
    (GlobalTheory.DblHeightInt.isStab_iff (GlobalTheory.StabHaar.isStab_stabK (σ := σ) B X₂) g.1 g.2).symm).trans ?_
  exact (key ⟨g.1, hg⟩).trans (Subgroup.mem_map_iff_mem (matHom_injective (AF F) σ X₂.Jᵀ)).symm
end GlobalTheory.DblHeightHerm
