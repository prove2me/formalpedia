-- Prove2me | solution 1 for GlobalTheory.OrbitTerm.covol_stabilizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:29:09.734811+00:00
-- url     : https://prove2.me/submissions/bd3f6405-8e37-4a24-9703-f94f37711429

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Definitions.hex_aa.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapInfiniteGLHaarMeasureMulLeftStatement
import Definitions.hex_20.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetNormSqEqOneOfMemLatticeAutStatement
import Definitions.hex_6b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureInterTranslateEqZeroOfCovolumeStatement
import Definitions.hex_11.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoordinatesInverseFirstColumnInfiniteGLStatement
import Definitions.hex_59.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InfiniteLatticeCovolumeSplitLatticeProdStatement
import Definitions.hex_a1.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLatticeCovolumeInverseIdealStatement
import Definitions.hex_9f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFundamentalDomainEmbeddedRowsLatticeStatement
import Definitions.hex_41.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralIoiCompConstDivChangeOfVarStatement
import Definitions.hex_5f.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemLatticeAutSplitIffFirstColSingleStatement
import Definitions.hex_92.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamentalStatement
import Definitions.hex_33.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDualStatement
import Definitions.hex_6f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeWithDensityDetNormSqStatement
import Definitions.hex_89.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeNonzeroVectorPairNormalFormsStatement
import Definitions.hex_cf.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeMeanSinglePairOrbitContribution
import Theorems.hex_59.hex_e2.Thm_GlobalTheory_OrbitTerm_exists_domain
import Theorems.hex_a0.hex_3c.Thm_GlobalTheory_OrbitTerm_FixesFirst_mul
import Theorems.hex_99.hex_ed.Thm_GlobalTheory_OrbitTerm_FixesFirst_inv
import Theorems.hex_fd.hex_63.Thm_GlobalTheory_OrbitTerm_FixesFirst_inv_col
import Theorems.hex_70.hex_26.Thm_GlobalTheory_OrbitTerm_fixesFirst_blk
import Theorems.hex_b1.hex_16.Thm_GlobalTheory_OrbitTerm_measurable_inv_col
import Theorems.hex_0c.hex_7b.Thm_GlobalTheory_OrbitTerm_map_withDensity_of_invariant
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_29.hex_f0.Thm_GlobalTheory_DetSlab_detNorm_mul
import Theorems.hex_b6.hex_8b.Thm_GlobalTheory_DetSlab_measurable_detNorm
import Theorems.hex_04.hex_06.Thm_GlobalTheory_FirstColumnCoord_blk_ss
import Theorems.hex_87.hex_3f.Thm_GlobalTheory_FirstColumnCoord_blk_sz
import Theorems.hex_c2.hex_58.Thm_GlobalTheory_FirstColumnCoord_blk_zs
import Theorems.hex_1f.hex_10.Thm_GlobalTheory_FirstColumnCoord_firstColumnBlockMatrix_apply_zero_zero
import Theorems.hex_71.hex_38.Thm_GlobalTheory_HaarLeftInv_detNorm_mul
import Theorems.hex_73.hex_9a.Thm_GlobalTheory_LatDom_detNorm_mul
import Theorems.hex_5d.hex_9b.Thm_GlobalTheory_LatDom_measurable_detNorm
import Theorems.hex_d4.hex_b1.Thm_GlobalTheory_LatDom_measurable_mul_left
import Theorems.hex_8c.hex_da.Thm_GlobalTheory_OrbitTerm_countable_autGL
import Theorems.hex_89.hex_61.Thm_GlobalTheory_OrbitTerm_covol_eq_of_aedisjoint
import Theorems.hex_94.hex_ce.Thm_GlobalTheory_OrbitTerm_detNorm_mul
import Theorems.hex_91.hex_9e.Thm_GlobalTheory_OrbitTerm_detNorm_pos_of_mem_autGL
import Theorems.hex_33.hex_f9.Thm_GlobalTheory_OrbitTerm_exists_inv_mem_autGL
import Theorems.hex_40.hex_22.Thm_GlobalTheory_OrbitTerm_haarGL_singular
import Theorems.hex_97.hex_d0.Thm_GlobalTheory_OrbitTerm_matInf_mul_assoc
import Theorems.hex_4b.hex_f7.Thm_GlobalTheory_OrbitTerm_measurableSet_detNorm_pos
import Theorems.hex_73.hex_b7.Thm_GlobalTheory_OrbitTerm_measurable_detNorm
import Theorems.hex_9d.hex_17.Thm_GlobalTheory_OrbitTerm_measurable_mul_left
import Theorems.hex_aa.hex_a4.Thm_GlobalTheory_OrbitTerm_mul_mem_autGL
import Theorems.hex_21.hex_27.Thm_GlobalTheory_OrbitTerm_mul_oneInf
import Theorems.hex_38.hex_4b.Thm_GlobalTheory_OrbitTerm_of_oneInf
import Theorems.hex_6d.hex_3e.Thm_GlobalTheory_OrbitTerm_oneInf_mem_autGL
import Theorems.hex_c8.hex_f4.Thm_GlobalTheory_OrbitTerm_oneInf_mul
import Theorems.hex_45.hex_7e.Thm_GlobalTheory_T_detNorm_eq_one_of_mem_autGL_var
import Theorems.hex_cc.hex_5e.Thm_GlobalTheory_T_exists_coordinates_inverseFirstColumn_infiniteGL
import Theorems.hex_12.hex_8a.Thm_GlobalTheory_T_exists_fundamentalDomain_embeddedRowsLattice
import Theorems.hex_a6.hex_5c.Thm_GlobalTheory_T_map_infiniteGLHaarMeasure_mul_left
import Theorems.hex_a3.hex_fd.Thm_GlobalTheory_T_mem_latticeAut_split_iff_firstCol_single
import Theorems.hex_6b.hex_42.Thm_GlobalTheory_mem_prodLpLattice
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FirstColumnCoord.blk_ss
attribute [local simp] GlobalTheory.FirstColumnCoord.blk_sz
attribute [local simp] GlobalTheory.FirstColumnCoord.blk_zs
attribute [local simp] GlobalTheory.FirstColumnCoord.firstColumnBlockMatrix_apply_zero_zero
attribute [local simp] GlobalTheory.mem_prodLpLattice
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.OrbitTerm
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.OrbitTerm
theorem _root_.solution (hE : IsTotallyComplex E) {k : ℕ} (hk : 1 ≤ k) (Λ : Submodule (𝓞 E) (Fin (k + 1) → E))
    (Λ₀ : Submodule (𝓞 E) (Fin 1 → E)) (Λ' : Submodule (𝓞 E) (Fin k → E)) (hΛ : Submodule.IsLattice E Λ)
    (hΛ₀ : Submodule.IsLattice E Λ₀) (hΛ' : Submodule.IsLattice E Λ')
    (hmem : ∀ y, y ∈ Λ ↔ (fun _ => y 0) ∈ Λ₀ ∧ Fin.tail y ∈ Λ') (f : ℝ → ENNReal) (hf : Measurable f)
    (Φ : VecInf E (k + 1) → ENNReal) (hΦ : Measurable Φ) :
    covol {x | x ∈ autGL E (k + 1) Λ ∧ FixesFirst x}
      ((haarGL E (k + 1)).withDensity fun g => f (detNorm E (k + 1) g) * Φ fun u a => (Matrix.of (g u))⁻¹ a 0)
      {g | 0 < detNorm E (k + 1) g} =
    (∫⁻ x, Φ x) * ENNReal.ofReal (covAt E 1 (latAt E 1 Λ₀ (oneInf E 1)) ^ k *
      (Formalism.HermitianLatticesTheory.vInv E ^ (Formalism.HermitianLatticesTheory.fDeg E * k) / covAt E k (latAt E k Λ' (oneInf E k)))) *
      (slabVol E k Λ' * ∫⁻ t in Set.Ioi (0 : ℝ), f t * ENNReal.ofReal t / ENNReal.ofReal t) := by
  obtain ⟨D', hD'm, hD'c, hD'd, hD'i⟩ := exists_domain hE hk Λ' hΛ'
  obtain ⟨P, hPm, hPv, hPc, hPd⟩ := GlobalTheory.T.exists_fundamentalDomain_embeddedRowsLattice E hE k Λ₀ Λ' hΛ₀ hΛ'
  obtain ⟨hh, TT, hhm, hTm, hdet, hequi, hint⟩ := GlobalTheory.T.exists_coordinates_inverseFirstColumn_infiniteGL E k hk
  have hstab := GlobalTheory.T.mem_latticeAut_split_iff_firstCol_single E k Λ Λ₀ Λ' hmem
  set G : MatInf E (k + 1) → ENNReal :=
    fun g => f (detNorm E (k + 1) g) * Φ fun u a => (Matrix.of (g u))⁻¹ a 0 with hG
  have hGm : Measurable G := (hf.comp measurable_detNorm).mul (hΦ.comp measurable_inv_col)
  set μ := (haarGL E (k + 1)).withDensity G with hμ
  set S : Set (MatInf E (k + 1)) := {x | x ∈ autGL E (k + 1) Λ ∧ FixesFirst x} with hS
  have hbox : ∀ (B : Set (MatInf E k)) (Q : Set (VecInf E k)), MeasurableSet B → MeasurableSet Q →
      μ {g | 0 < detNorm E (k + 1) g ∧ hh g ∈ B ∧ TT g ∈ Q} = (∫⁻ x, Φ x) * volume Q *
        ∫⁻ h in B, f (detNorm E k h) * ENNReal.ofReal (detNorm E k h) ∂(haarGL E k) := by
    intro B Q hB hQ
    have hm : MeasurableSet {g | 0 < detNorm E (k + 1) g ∧ hh g ∈ B ∧ TT g ∈ Q} :=
      measurableSet_detNorm_pos.inter ((hhm hB).inter (hTm hQ))
    have h1 := hint (B.indicator fun h => f (detNorm E k h)) (Q.indicator 1) Φ
      ((hf.comp measurable_detNorm).indicator hB) (measurable_const.indicator hQ) hΦ
    rw [lintegral_indicator_one hQ] at h1
    rw [hμ, withDensity_apply _ hm, ← lintegral_indicator hm, ← lintegral_indicator hB]
    have h2 : ∀ h, B.indicator (fun h => f (detNorm E k h) * ENNReal.ofReal (detNorm E k h)) h =
        B.indicator (fun h => f (detNorm E k h)) h * ENNReal.ofReal (detNorm E k h) := fun h => by
      by_cases hhB : h ∈ B <;> simp [hhB]
    simp only [h2]
    rw [← h1]
    refine lintegral_congr_ae ?_
    have hae : ∀ᵐ g ∂(haarGL E (k + 1)), g ∈ {g | 0 < detNorm E (k + 1) g} := haarGL_singular (by omega)
    filter_upwards [hae] with g hg
    have hg' : 0 < detNorm E (k + 1) g := hg
    by_cases h3 : hh g ∈ B <;> by_cases h4 : TT g ∈ Q <;> simp [Set.indicator, h3, h4, hg', hG, hdet g hg']
  have hSmul : ∀ γ ∈ S, ∀ δ ∈ S, γ * δ ∈ S := fun γ hγ δ hδ => ⟨mul_mem_autGL hγ.1 hδ.1, hγ.2.mul hδ.2⟩
  have hSinv : ∀ γ ∈ S, ∃ δ ∈ S, δ * γ = oneInf E (k + 1) ∧ γ * δ = oneInf E (k + 1) := fun γ hγ => by
    obtain ⟨δ, hδ, h1, h2⟩ := exists_inv_mem_autGL hγ.1
    exact ⟨δ, ⟨hδ, hγ.2.inv h1⟩, h1, h2⟩
  have hSpos : ∀ γ ∈ S, 0 < detNorm E (k + 1) γ := fun γ hγ => detNorm_pos_of_mem_autGL hγ.1
  have hμinv : ∀ γ ∈ S, μ.map (fun x => γ * x) = μ := fun γ hγ =>
    map_withDensity_of_invariant _ (measurable_mul_left γ) (GlobalTheory.T.map_infiniteGLHaarMeasure_mul_left E _ γ (hSpos γ hγ)) hGm fun x => by
      simp only [hG]
      rw [detNorm_mul, GlobalTheory.T.detNorm_eq_one_of_mem_autGL_var E hE _ Λ hΛ γ hγ.1, one_mul, hγ.2.inv_col (hSpos γ hγ)]
  set D : Set (MatInf E (k + 1)) := {g | 0 < detNorm E (k + 1) g ∧ hh g ∈ D' ∧ TT g ∈ P} with hD
  have hDm : MeasurableSet D := measurableSet_detNorm_pos.inter ((hhm hD'm).inter (hTm hPm))
  have hdis : ∀ γ ∈ S, γ ≠ oneInf E (k + 1) → μ {x | x ∈ D ∧ γ * x ∈ D} = 0 := by
    intro γ hγ hne
    obtain ⟨hβ, τ, hτ, hτγ⟩ := (hstab γ hγ.2).1 hγ.1
    set β : MatInf E k := fun w a b => γ w a.succ b.succ with hβdef
    by_cases hb : β = oneInf E k
    · have : {x | x ∈ D ∧ γ * x ∈ D} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun x hx => hne ?_
        obtain ⟨-, h2⟩ := hequi x γ hx.1.1 (hSpos γ hγ) hγ.2 β fun _ _ _ => rfl
        have h3 : TT (γ * x) = fun w b => TT x w b + w.embedding (τ b) := by
          funext w b
          have := congrFun (h2 w) b
          rw [hb, of_oneInf, Matrix.vecMul_one] at this
          rw [this, ← hτγ]; rfl
        have h4 : τ = 0 := hPd (TT x) τ hτ hx.1.2.2 (h3 ▸ hx.2.2.2)
        funext w a b
        refine Fin.cases ?_ (fun b => ?_) b
        · exact hγ.2 w a
        refine Fin.cases ?_ (fun a => ?_) a
        · rw [hτγ, h4]; simp [oneInf, (Fin.succ_ne_zero b).symm]
        · have := congrFun (congrFun (congrFun hb w) a) b
          simpa [oneInf] using this
      rw [this, measure_empty]
    · have hBm : MeasurableSet {x | x ∈ D' ∧ β * x ∈ D'} := hD'm.inter (measurable_mul_left β hD'm)
      have h0 := hbox _ Set.univ hBm MeasurableSet.univ
      rw [setLIntegral_measure_zero _ _ (hD'd β hβ hb), mul_zero] at h0
      refine measure_mono_null (fun x hx => ?_) h0
      obtain ⟨h1, -⟩ := hequi x γ hx.1.1 (hSpos γ hγ) hγ.2 β fun _ _ _ => rfl
      exact ⟨hx.1.1, ⟨hx.1.2.1, h1 ▸ hx.2.2.1⟩, trivial⟩
  rw [covol_eq_of_aedisjoint S μ {g | 0 < detNorm E (k + 1) g} D ((countable_autGL Λ).mono fun x hx => hx.1)
    (fun γ _ => measurable_mul_left γ) hμinv ?_ hDm (fun x hx => hx.1) ?_ ?_]
  · rw [hbox D' P hD'm hPm, hPv,
      hD'i (fun t => f t * ENNReal.ofReal t) (hf.mul ENNReal.measurable_ofReal)]
  · intro γ hγ
    obtain ⟨δ, hδ, h1, h2⟩ := hSinv γ hγ
    exact ⟨δ, hδ, fun x => by rw [← matInf_mul_assoc, h1, oneInf_mul],
      fun x => by rw [← matInf_mul_assoc, h2, oneInf_mul]⟩
  · intro g hg
    have hg' : 0 < detNorm E (k + 1) g := hg
    obtain ⟨β, hβ, hβD⟩ := hD'c (hh g) (by rw [hdet g hg']; exact hg')
    have hγ₁ : blk 0 β ∈ S := ⟨(hstab _ (fixesFirst_blk 0 β)).2 ⟨hβ, 0, fun y _ => by
      rw [zero_dotProduct]; exact Λ₀.zero_mem, fun w b => by simp [blk]⟩, fixesFirst_blk 0 β⟩
    have hg₁ : 0 < detNorm E (k + 1) (blk 0 β * g) := by
      rw [detNorm_mul]; exact mul_pos (hSpos _ hγ₁) hg'
    obtain ⟨h1, -⟩ := hequi g (blk 0 β) hg' (hSpos _ hγ₁) hγ₁.2 β fun _ _ _ => rfl
    obtain ⟨τ, hτ, hτP⟩ := hPc (TT (blk 0 β * g))
    have hγ₂ : blk (fun w b => w.embedding (τ b)) (oneInf E k) ∈ S :=
      ⟨(hstab _ (fixesFirst_blk _ _)).2 ⟨oneInf_mem_autGL Λ', τ, hτ, fun w b => rfl⟩, fixesFirst_blk _ _⟩
    obtain ⟨h2, h3⟩ := hequi (blk 0 β * g) _ hg₁ (hSpos _ hγ₂) hγ₂.2 (oneInf E k) fun _ _ _ => rfl
    refine ⟨_, hSmul _ hγ₂ _ hγ₁, ?_⟩
    rw [matInf_mul_assoc]
    refine ⟨by rw [detNorm_mul]; exact mul_pos (hSpos _ hγ₂) hg₁, by rw [h2, oneInf_mul, h1]; exact hβD, ?_⟩
    convert hτP using 1
    funext w b
    have := congrFun (h3 w) b
    rw [of_oneInf, Matrix.vecMul_one] at this
    exact this
  · intro γ hγ δ hδ hne
    obtain ⟨ε, hε, h1, h2⟩ := hSinv γ hγ
    have hne' : δ * ε ≠ oneInf E (k + 1) := fun h => hne (by
      rw [← oneInf_mul γ, ← h, matInf_mul_assoc, h1, mul_oneInf])
    have h0 := hdis _ (hSmul δ hδ ε hε) hne'
    have hm : MeasurableSet {x | x ∈ D ∧ δ * ε * x ∈ D} := hDm.inter (measurable_mul_left (δ * ε) hDm)
    rw [← hμinv γ hγ, Measure.map_apply (measurable_mul_left γ) hm] at h0
    refine measure_mono_null (fun x hx => ?_) h0
    refine ⟨hx.1, ?_⟩
    show δ * ε * (γ * x) ∈ D
    rw [matInf_mul_assoc, ← matInf_mul_assoc ε, h1, oneInf_mul]
    exact hx.2
end GlobalTheory.OrbitTerm
