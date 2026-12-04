-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EpConvB.clause_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:04:10.679793+00:00
-- url     : https://prove2.me/submissions/2dad75b0-362c-4327-a743-d909ed86f596

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_02.hex_0e.Def_GroundTheory_GlobalFields_TateThesis_TateMain
import Definitions.hex_db.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousAdeleWeight
import Definitions.hex_05.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtra
import Definitions.hex_bb.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneAddInvPowMulRpowLe
import Theorems.hex_47.hex_f1.Thm_GlobalTheory_CompanionTheory_EpConvB_integrable_weight
import Theorems.hex_54.hex_32.Thm_GlobalTheory_CompanionTheory_EpConvB_exists_majorant
import Theorems.hex_67.hex_12.Thm_GlobalTheory_CompanionTheory_EpConvB_theta_bound
import Theorems.hex_fe.hex_c6.Thm_GlobalTheory_CompanionTheory_EpConvB_lineInt_nonneg
import Theorems.hex_fb.hex_e3.Thm_GlobalTheory_CompanionTheory_EpConvB_lineFn_mul_diagonal
import Theorems.hex_ea.hex_a9.Thm_GlobalTheory_CompanionTheory_EpConvB_lineInt_smul
import Theorems.hex_8b.hex_d2.Thm_GlobalTheory_CompanionTheory_EpConvB_integrable_lineFn
import Theorems.hex_98.hex_17.Thm_GlobalTheory_CompanionTheory_EpConvB_summable_lineInt
import Theorems.hex_aa.hex_18.Thm_GlobalTheory_CompanionTheory_EpConvB_adeleWeight_zero
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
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
attribute [local simp] GlobalTheory.CompanionTheory.EpConvB.adeleWeight_zero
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpConvB
open NumberField NumberField.mixedEmbedding IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup PositivityTheory.RgEis
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.EpConvB
theorem _root_.solution {Ψ : (ι → 𝔸[K]) → ℂ} (hΨ : Ψ ∈ GJMatrix.schwartzBruhatPi K ι) (x : ℝ)
    (C : Set (GL ι 𝔸[K])) (hx : max 1 (Fintype.card ι : ℝ) < x) (hC : IsCompact C) :
    ∃ u : Projectivization K (ι → K) → ℝ, Summable u ∧ ∀ m ∈ C, ∀ l,
      ∫ t : IdeleGroup K, ‖Ψ ((t : 𝔸[K]) • ((m : Matrix ι ι 𝔸[K]) *ᵥ ratV l.rep))‖ *
        (ideleModule K t : ℝ) ^ x ∂ideleMeasure K ≤ u l := by
  have hx1 : 1 < x := (le_max_left _ _).trans_lt hx
  have hxN : (Fintype.card ι : ℝ) < x := (le_max_right _ _).trans_lt hx
  set n := Fintype.card ι - 1
  have hx2 : 1 < x - (n : ℝ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
    · have : n = 0 := by simp [n, h0]
      simpa [this] using hx1
    · have : (n : ℝ) = (Fintype.card ι : ℝ) - 1 := by
        simp only [n]
        rw [Nat.cast_sub h0]
        simp
      rw [this]
      linarith
  obtain ⟨A₁, h₁⟩ := integrable_weight (K := K) hx1
  obtain ⟨A₂, h₂⟩ := integrable_weight (K := K) hx2
  set A := max (max A₁ A₂) (Module.finrank ℚ K + 1)
  have hA₁ : A₁ ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hA₂ : A₂ ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hAd : Module.finrank ℚ K < A := Nat.lt_of_succ_le (le_max_right _ _)
  obtain ⟨M, L, hM, hb⟩ := exists_majorant hΨ hC A
  obtain ⟨c, hc, hθ⟩ := theta_bound L hAd
  have hsum := summable_lineInt (ι := ι) hx1 hc (h₁ L A hA₁) (h₂ L A hA₂) hθ
  have hex : ∀ l : Projectivization K (ι → K), ∃ i, l.rep i ≠ 0 := fun l ↦ by
    by_contra h
    push_neg at h
    exact l.rep_nonzero (funext h)
  choose ix hix using hex
  set ν : Projectivization K (ι → K) → ι → K := fun l j ↦ (l.rep (ix l))⁻¹ * l.rep j
  have hν1 : ∀ l, ν l (ix l) = 1 := fun l ↦ inv_mul_cancel₀ (hix l)
  have hinj : Function.Injective ν := by
    intro l l' h
    rw [← l.mk_rep, ← l'.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨(l.rep (ix l)) * (l'.rep (ix l'))⁻¹, funext fun j ↦ ?_⟩
    have := congrFun h j
    simp only [ν] at this
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, ← this, ← mul_assoc, mul_inv_cancel₀ (hix l), one_mul]
  refine ⟨fun l ↦ M * ∑ i, if ν l i = 1 then lineInt L A x (ν l) else 0,
    (summable_sum fun i _ ↦ (hsum i).comp_injective hinj).mul_left M, ?_⟩
  intro m hm l
  have hlin : lineInt L A x (ν l) = lineInt L A x l.rep :=
    lineInt_smul L A x l.rep (Units.mk0 _ (inv_ne_zero (hix l)))
  have hle : lineInt L A x (ν l) ≤ ∑ i, if ν l i = 1 then lineInt L A x (ν l) else 0 := by
    have := Finset.single_le_sum (f := fun i ↦ if ν l i = 1 then lineInt L A x (ν l) else 0)
      (fun i _ ↦ by split_ifs; exacts [lineInt_nonneg _ _ _ _, le_rfl]) (Finset.mem_univ (ix l))
    simpa only [hν1, if_true] using this
  have hintν : Integrable (lineFn L A x (ν l)) (ideleMeasure K) :=
    integrable_lineFn (by linarith) (h₁ L A hA₁) (hν1 l)
  have hintr : Integrable (lineFn L A x l.rep) (ideleMeasure K) := by
    have h := hintν.comp_mul_right (diagonal K (Units.mk0 _ (hix l)))
    refine h.congr (Eventually.of_forall fun t ↦ ?_)
    simp only [lineFn_mul_diagonal]
    congr 1
    funext j
    simp only [ν, Units.val_mk0]
    rw [← mul_assoc, mul_inv_cancel₀ (hix l), one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hle hM)
  rw [hlin, lineInt, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun t ↦ by
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (ideleModule K t).2.le _)) (hintr.const_mul M)
    (Eventually.of_forall fun t ↦ ?_)
  have hsm : (t : 𝔸[K]) • ((m : Matrix ι ι 𝔸[K]) *ᵥ ratV l.rep) =
      (m : Matrix ι ι 𝔸[K]) *ᵥ ((t : 𝔸[K]) • ratV l.rep) := (Matrix.mulVec_smul _ _ _).symm
  have h3 := hb m hm ((t : 𝔸[K]) • ratV l.rep)
  rw [← hsm] at h3
  have hs0 : 0 ≤ (ideleModule K t : ℝ) ^ x := Real.rpow_nonneg (ideleModule K t).2.le _
  calc _ ≤ (M * ∏ i, adeleWeight L A (((t : 𝔸[K]) • ratV l.rep) i)) * (ideleModule K t : ℝ) ^ x :=
        mul_le_mul_of_nonneg_right h3 hs0
    _ = M * lineFn L A x l.rep t := by
        simp only [lineFn, tw, mul_assoc]
        rfl
end GlobalTheory.CompanionTheory.EpConvB
