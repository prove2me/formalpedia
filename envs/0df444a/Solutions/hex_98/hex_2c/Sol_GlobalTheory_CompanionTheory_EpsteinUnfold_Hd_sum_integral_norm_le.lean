-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EpsteinUnfold.Hd.sum_integral_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T19:47:00.171255+00:00
-- url     : https://prove2.me/submissions/084e1d8c-f724-4a91-912e-31856faef57b

import Mathlib
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_3c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNormTheta2TailLeOfLeOne
import Definitions.hex_aa.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearChangeMemSchwartzBruhatPiStatement
import Definitions.hex_ab.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSummableMajorantLatticeSumStatement
import Definitions.hex_5a.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSubValueZeroRapidDecayStatement
import Definitions.hex_bd.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ThetaCScalCEq
import Definitions.hex_c1.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ExistsSchwartzBruhatPiMajorant
import Theorems.hex_74.hex_5d.Thm_GlobalTheory_CompanionTheory_EpsteinUnfold_Hd_tsum_finset_le
import Theorems.hex_c2.hex_76.Thm_GlobalTheory_CompanionTheory_EpsteinUnfold_Hd_integrable_Gc
import Theorems.hex_51.hex_e0.Thm_GlobalTheory_CompanionTheory_EpsteinUnfold_Hd_norm_Gc_diagonal_mul
import Theorems.hex_77.hex_44.Thm_GlobalTheory_CompanionTheory_EpsteinUnfold_Hd_exists_bound
import Theorems.hex_29.hex_cd.Thm_GlobalTheory_CompanionTheory_EpsteinUnfold_Hd_integrable_exp_neg_abs_log
import Theorems.hex_60.hex_6e.Thm_GlobalTheory_CompanionTheory_EpsteinUnfold_Hd_pow_bound
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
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
import Theorems.hex_52.hex_04.Thm_GroundTheory_Global_integral_ideleMeasure_eq_integral_fundamentalDomain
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
    (hF : F ∈ schwartzBruhatPi k ι) (ω : HeckeCharacter k) {z : ℂ} (hz : (Fintype.card ι : ℝ) < z.re)
    (hz1 : 1 < z.re) :
    ∃ B : ℝ, ∀ S : Finset (Projectivization k (ι → k)),
      ∑ l ∈ S, ∫ x, ‖Gc F ω z l x‖ ∂ideleMeasure k ≤ B := by
  obtain ⟨r, hr⟩ := exists_nat_ge (z.re + 1)
  set δ : ℝ := min (z.re - Fintype.card ι) 1 with hδdef
  have hδ : 0 < δ := lt_min (by linarith) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδ2 : δ ≤ z.re - Fintype.card ι := min_le_left _ _
  obtain ⟨M, hM0, hM⟩ := exists_bound w hF r
  set E := normOneFundamentalDomain k with hE
  haveI : IsFiniteMeasure ((normOneMeasure k).restrict E) :=
    ⟨by simpa using normOneMeasure_normOneFundamentalDomain_lt_top k⟩
  set V : ℝ := ((normOneMeasure k).restrict E).real Set.univ with hV
  set ρ : {x : ℝ // 0 < x} → ℝ := fun t ↦ M * Real.exp (-(δ * |Real.log t|)) with hρ
  have hρi : Integrable (fun t ↦ V • ρ t) posRealMeasure :=
    ((integrable_exp_neg_abs_log hδ).const_mul M).smul V
  refine ⟨∫ t, V • ρ t ∂posRealMeasure, fun S ↦ ?_⟩
  set ψ : IdeleGroup k → ℝ := fun x ↦ ∑ l ∈ S, ‖Gc F ω z l x‖ with hψdef
  have hψ : Integrable ψ (ideleMeasure k) :=
    integrable_finset_sum _ fun c _ ↦ (integrable_Gc hF ω hz1 c).norm
  have h1 : ∑ l ∈ S, ∫ x, ‖Gc F ω z l x‖ ∂ideleMeasure k = ∫ x, ψ x ∂ideleMeasure k :=
    (integral_finset_sum _ fun c _ ↦ (integrable_Gc hF ω hz1 c).norm).symm
  have hnn : ∀ x, 0 ≤ ψ x := fun x ↦ Finset.sum_nonneg fun c _ ↦ norm_nonneg _
  rw [h1, integral_ideleMeasure_eq_integral_fundamentalDomain w hψ]
  refine integral_mono_of_nonneg (ae_of_all _ fun t ↦ ?_) hρi (ae_of_all _ fun t ↦ ?_)
  · exact integral_nonneg fun u ↦ tsum_nonneg fun d ↦ hnn _
  · have hpt : ∀ u ∈ E, ∑' ξ : kˣ, ψ (diagonal k ξ * moduleSection w t * (u : IdeleGroup k)) ≤ ρ t := by
      intro u hu
      set x : IdeleGroup k := moduleSection w t * (u : IdeleGroup k) with hx
      have hmod : (ideleModule k x : ℝ) = t := by
        have hu1 : ideleModule k (u : IdeleGroup k) = 1 := u.2
        rw [hx, map_mul, ideleModule_moduleSection, hu1, mul_one]
      have h2 : ∀ ξ : kˣ, ψ (diagonal k ξ * moduleSection w t * (u : IdeleGroup k)) =
          (∑ l ∈ S, ‖F (((scalC x : GL ι 𝔸[k]) : Matrix ι ι 𝔸[k]) *ᵥ ratV ((ξ : k) • l.rep))‖) *
            (t : ℝ) ^ z.re := by
        intro ξ
        have e : diagonal k ξ * moduleSection w t * (u : IdeleGroup k) = diagonal k ξ * x :=
          mul_assoc _ _ _
        rw [e]
        show ∑ l ∈ S, ‖Gc F ω z l (diagonal k ξ * x)‖ = _
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [norm_Gc_diagonal_mul, hmod]
      simp only [h2]
      rw [tsum_mul_right]
      have ht0 : 0 < (t : ℝ) := t.2
      have hp : 0 ≤ (t : ℝ) ^ z.re := Real.rpow_nonneg ht0.le _
      have h3 := tsum_finset_le hF (scalC x) S
      obtain ⟨hb1, hb2⟩ := hM t u hu
      obtain ⟨hc1, hc2⟩ := pow_bound hδ1 hδ2 hδ hr ht0
      rcases le_total 1 (t : ℝ) with h | h
      · calc _ ≤ (((t : ℝ) ^ r)⁻¹ * M) * (t : ℝ) ^ z.re :=
              mul_le_mul_of_nonneg_right (h3.trans (hb1 h)) hp
          _ = M * (((t : ℝ) ^ r)⁻¹ * (t : ℝ) ^ z.re) := by ring
          _ ≤ ρ t := mul_le_mul_of_nonneg_left (hc1 h) hM0
      · calc _ ≤ (((t : ℝ) ^ Fintype.card ι)⁻¹ * M) * (t : ℝ) ^ z.re :=
              mul_le_mul_of_nonneg_right (h3.trans (hb2 h)) hp
          _ = M * (((t : ℝ) ^ Fintype.card ι)⁻¹ * (t : ℝ) ^ z.re) := by ring
          _ ≤ ρ t := mul_le_mul_of_nonneg_left (hc2 h) hM0
    have h4 := integral_mono_of_nonneg (μ := (normOneMeasure k).restrict E)
      (f := fun u : normOneSubgroup k ↦
        ∑' ξ : kˣ, ψ (diagonal k ξ * moduleSection w t * (u : IdeleGroup k)))
      (g := fun _ ↦ ρ t) (ae_of_all _ fun u ↦ tsum_nonneg fun d ↦ hnn _) (integrable_const _)
      ((ae_restrict_iff' (measurableSet_normOneFundamentalDomain k)).2 (ae_of_all _ hpt))
    simpa [hV] using h4
end GlobalTheory.CompanionTheory.EpsteinUnfold.Hd
