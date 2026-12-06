-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EpsteinUnfold.Hd.exists_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T18:46:25.508639+00:00
-- url     : https://prove2.me/submissions/2b4a7624-64d0-4af4-a716-48e1713effbd

import Mathlib
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_3c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNormTheta2TailLeOfLeOne
import Definitions.hex_aa.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearChangeMemSchwartzBruhatPiStatement
import Definitions.hex_ab.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSummableMajorantLatticeSumStatement
import Definitions.hex_5a.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSubValueZeroRapidDecayStatement
import Definitions.hex_bd.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ThetaCScalCEq
import Definitions.hex_c1.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ExistsSchwartzBruhatPiMajorant
import Theorems.hex_1e.hex_1d.Thm_GlobalTheory_CompanionTheory_EpsteinUnfold_Hd_exists_schwartzBruhatPi_majorant
import Theorems.hex_44.hex_e7.Thm_GlobalTheory_CompanionTheory_EpsteinUnfold_Hd_scalC_mul
import Theorems.hex_33.hex_27.Thm_GlobalTheory_CompanionTheory_EpsteinUnfold_Hd_continuous_scalC
import Theorems.hex_d8.hex_16.Thm_GlobalTheory_CompanionTheory_EpsteinUnfold_Hd_summable_norm_col
import Theorems.hex_0f.hex_3e.Thm_GlobalTheory_CompanionTheory_EpsteinUnfold_Hd_thetaC_sub_eq
import Theorems.hex_78.hex_eb.Thm_GlobalTheory_CompanionTheory_EpsteinRankN_Hd_thetaC_scalC_eq
import Theorems.hex_08.hex_89.Thm_GlobalTheory_T_theta_sub_value_zero_rapid_decay
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_34.hex_17.Thm_GroundTheory_Automorphic_GJMatrix_adelicFourierPi_mem_schwartzBruhatPi
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_44.hex_26.Thm_GroundTheory_Global_HeckeCharacter_coeffTerm_bot
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_2c.hex_27.Thm_GroundTheory_Global_IdeleGroup_toFinite_ofFinite
import Theorems.hex_be.hex_54.Thm_GroundTheory_Global_IdeleGroup_toInfinite_ofFinite
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_91.hex_74.Thm_GroundTheory_Global_coe_circleToUnits
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Global.HeckeCharacter.coeffTerm_bot
attribute [local simp] GroundTheory.Global.HeckeCharacter.toIdele_diagonal
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.toFinite_ofFinite
attribute [local simp] GroundTheory.Global.IdeleGroup.toInfinite_ofFinite
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.coe_circleToUnits
attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk



set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.He2M1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix IdeleGroup PositivityTheory.RgEis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpsteinUnfold GlobalTheory.CompanionTheory.EpsteinUnfold.Hd
open NumberField.mixedEmbedding
open scoped SchwartzMap Classical
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.EpsteinUnfold.Hd
theorem _root_.solution (w : InfinitePlace k) {F : (ι → 𝔸[k]) → ℂ}
    (hF : F ∈ schwartzBruhatPi k ι) (r : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : {x : ℝ // 0 < x}, ∀ u ∈ normOneFundamentalDomain k,
      (1 ≤ (t : ℝ) → ∑' ξ : {ξ : ι → k // ξ ≠ 0},
        ‖F (((scalC (moduleSection w t * (u : IdeleGroup k)) : GL ι 𝔸[k]) : Matrix ι ι 𝔸[k]) *ᵥ
          ratV ξ.1)‖ ≤ ((t : ℝ) ^ r)⁻¹ * M) ∧
      ((t : ℝ) ≤ 1 → ∑' ξ : {ξ : ι → k // ξ ≠ 0},
        ‖F (((scalC (moduleSection w t * (u : IdeleGroup k)) : GL ι 𝔸[k]) : Matrix ι ι 𝔸[k]) *ᵥ
          ratV ξ.1)‖ ≤ ((t : ℝ) ^ Fintype.card ι)⁻¹ * M) := by
  obtain ⟨G, hG, ρ, hGρ, hFρ⟩ := exists_schwartzBruhatPi_majorant hF
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x ↦ (norm_nonneg _).trans (hFρ x)
  have hnorm : ∀ x, ‖G x‖ = ρ x := fun x ↦ by
    rw [hGρ, Complex.norm_real, Real.norm_of_nonneg (hρ0 x)]
  have hφ : Continuous fun u : normOneSubgroup k ↦ (scalC (u : IdeleGroup k) : GL ι 𝔸[k]) :=
    continuous_scalC.comp continuous_subtype_val
  have hφ' : Continuous fun u : normOneSubgroup k ↦ (scalC (u : IdeleGroup k)⁻¹ : GL ι 𝔸[k]) :=
    continuous_scalC.comp (continuous_inv.comp continuous_subtype_val)
  have hE := isCompact_closure_normOneFundamentalDomain k
  obtain ⟨M₁, h₁⟩ := GlobalTheory.T.theta_sub_value_zero_rapid_decay w hG (hE.image hφ) r
  obtain ⟨M₀, h₀⟩ := GlobalTheory.T.theta_sub_value_zero_rapid_decay w (adelicFourierPi_mem_schwartzBruhatPi hG) (hE.image hφ') 0
  set N := Fintype.card ι with hN

  have hsr : ∀ h : GL ι 𝔸[k], Summable fun ξ : ι → k ↦ ρ ((h : Matrix ι ι 𝔸[k]) *ᵥ ratV ξ) := by
    intro h
    simpa only [hnorm] using summable_norm_col hG h
  have hsF : ∀ h : GL ι 𝔸[k], ∑' ξ : {ξ : ι → k // ξ ≠ 0}, ‖F ((h : Matrix ι ι 𝔸[k]) *ᵥ ratV ξ.1)‖ ≤
      ∑' ξ : {ξ : ι → k // ξ ≠ 0}, ρ ((h : Matrix ι ι 𝔸[k]) *ᵥ ratV ξ.1) := fun h ↦
    ((summable_norm_col hF h).subtype _).tsum_le_tsum (fun ξ ↦ hFρ _) ((hsr h).subtype _)
  have htail : ∀ h : GL ι 𝔸[k], ∑' ξ : {ξ : ι → k // ξ ≠ 0}, ρ ((h : Matrix ι ι 𝔸[k]) *ᵥ ratV ξ.1) =
      ‖thetaC G h - G 0‖ := by
    intro h
    rw [thetaC_sub_eq hG]
    simp only [hGρ]
    rw [← Complex.ofReal_tsum, Complex.norm_real,
      Real.norm_of_nonneg (tsum_nonneg fun _ ↦ hρ0 _)]
  have hall : ∀ h : GL ι 𝔸[k], ∑' ξ : {ξ : ι → k // ξ ≠ 0}, ρ ((h : Matrix ι ι 𝔸[k]) *ᵥ ratV ξ.1) ≤
      ‖thetaC G h‖ := by
    intro h
    have h1 := Summable.tsum_subtype_le (fun ξ : ι → k ↦ ρ ((h : Matrix ι ι 𝔸[k]) *ᵥ ratV ξ))
      {ξ | ξ ≠ 0} (fun ξ ↦ hρ0 _) (hsr h)
    refine h1.trans (le_of_eq ?_)
    rw [thetaC]
    simp only [hGρ]
    rw [← Complex.ofReal_tsum, Complex.norm_real,
      Real.norm_of_nonneg (tsum_nonneg fun _ ↦ hρ0 _)]
  refine ⟨max (max M₁ (‖adelicFourierPi k G 0‖ + M₀)) 0, le_max_right _ _, fun t u hu ↦
    ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩⟩
  · have hm : u ∈ closure (normOneFundamentalDomain k) := subset_closure hu
    have h2 := h₁ _ (Set.mem_image_of_mem _ hm) t ht
    rw [← scalC_mul] at h2
    refine (hsF _).trans ?_
    rw [htail]
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by have := t.2; positivity))
    exact (le_max_left _ _).trans (le_max_left _ _)
  · have hm : u ∈ closure (normOneFundamentalDomain k) := subset_closure hu
    have ht0 : (0 : ℝ) < t := t.2
    have hT : (1 : ℝ) ≤ ((t⁻¹ : {x : ℝ // 0 < x}) : ℝ) := (one_le_inv₀ t.2).2 ht
    have h2 := h₀ _ (Set.mem_image_of_mem _ hm) t⁻¹ hT
    rw [pow_zero, inv_one, one_mul, map_inv, ← scalC_mul, ← mul_inv] at h2
    have hθ : ‖thetaC (adelicFourierPi k G)
        (scalC (moduleSection w t * (u : IdeleGroup k))⁻¹ : GL ι 𝔸[k])‖ ≤
        ‖adelicFourierPi k G 0‖ + M₀ := by
      have := norm_sub_norm_le
        (thetaC (adelicFourierPi k G)
          (scalC (moduleSection w t * (u : IdeleGroup k))⁻¹ : GL ι 𝔸[k]))
        (adelicFourierPi k G 0)
      linarith
    have hmod : (ideleModule k (moduleSection w t * (u : IdeleGroup k)) : ℝ) = t := by
      have hu1 : ideleModule k (u : IdeleGroup k) = 1 := u.2
      rw [map_mul, ideleModule_moduleSection, hu1, mul_one]
    refine ((hsF _).trans (hall _)).trans ?_
    rw [GlobalTheory.CompanionTheory.EpsteinRankN.Hd.thetaC_scalC_eq hG, hmod, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left (hθ.trans ?_) (by positivity)
    exact (le_max_right _ _).trans (le_max_left _ _)
end GlobalTheory.CompanionTheory.EpsteinUnfold.Hd
