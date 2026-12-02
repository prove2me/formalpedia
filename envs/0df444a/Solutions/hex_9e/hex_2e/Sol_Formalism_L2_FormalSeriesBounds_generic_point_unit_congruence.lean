-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.generic_point_unit_congruence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:08:46.02644+00:00
-- url     : https://prove2.me/submissions/e94f0a33-1a5f-4dd1-bbd3-9ccd03462fbc

import Definitions.hex_be.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_PowerSeriesFrobeniusCongruence
import Definitions.hex_87.hex_b2.Def_Formalism_LocalToGlobal_CharacterGerms_SubstSubst
import Definitions.hex_54.hex_ce.Def_Formalism_SharpRestriction_GrowthBounds_GenIntSPsubst
import Theorems.hex_70.hex_60.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_gen_mm_add
import Theorems.hex_ee.hex_96.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_gen_mm_zero
import Theorems.hex_2e.hex_7b.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_GenLow_mul
import Theorems.hex_63.hex_a5.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_gen_pw
import Theorems.hex_d0.hex_8d.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_gen_low_inV
import Theorems.hex_09.hex_18.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_gen_intS_X
import Theorems.hex_14.hex_50.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_gen_intS_psubst
import Theorems.hex_ea.hex_5a.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_gen_cc_psubst
import Theorems.hex_c1.hex_17.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_gen_van_exp
import Theorems.hex_91.hex_80.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_genS_cc
import Theorems.hex_df.hex_5f.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_subst_genL
import Theorems.hex_17.hex_06.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_genL_alongCv
import Theorems.hex_ac.hex_14.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_genL_sum
import Theorems.hex_0f.hex_b2.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_hAt_subst
import Theorems.hex_8c.hex_ff.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_gen_van_hAt
import Theorems.hex_d3.hex_e8.Thm_Formalism_BaseCaseIdentities_HasWtG_mul
import Theorems.hex_2b.hex_82.Thm_Formalism_BaseCaseIdentities_HasWtG_one
import Theorems.hex_0a.hex_50.Thm_Formalism_BaseCaseIdentities_HasWtG_pow
import Theorems.hex_48.hex_3f.Thm_Formalism_BaseCaseIdentities_HasWt_mul
import Theorems.hex_9a.hex_46.Thm_Formalism_BaseCaseIdentities_HasWt_one
import Theorems.hex_70.hex_f1.Thm_Formalism_BaseCaseIdentities_HasWt_pow
import Theorems.hex_d2.hex_6d.Thm_Formalism_BaseCaseIdentities_HasWt_sub
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_aa.hex_42.Thm_Formalism_BaseCaseIdentities_OrdGE_pow
import Theorems.hex_6c.hex_37.Thm_Formalism_BaseCaseIdentities_OrdGE_sub
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_61.hex_dc.Thm_Formalism_L2_FormalSeriesBounds_Agr_symm
import Theorems.hex_bb.hex_13.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mul
import Theorems.hex_bb.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mvExp
import Theorems.hex_6d.hex_fa.Thm_Formalism_L2_FormalSeriesBounds_EqOn_pow
import Theorems.hex_e7.hex_a2.Thm_Formalism_L2_FormalSeriesBounds_EqOn_prod
import Theorems.hex_c5.hex_2d.Thm_Formalism_L2_FormalSeriesBounds_InL_rescale
import Theorems.hex_df.hex_44.Thm_Formalism_L2_FormalSeriesBounds_InL_sub
import Theorems.hex_16.hex_85.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_sub
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_45.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_one
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod
import Theorems.hex_65.hex_f0.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sub
import Theorems.hex_1b.hex_2d.Thm_Formalism_L2_FormalSeriesBounds_VF_ge_of_pow_eq_one
import Theorems.hex_e3.hex_84.Thm_Formalism_L2_FormalSeriesBounds_VP_hs
import Theorems.hex_f0.hex_57.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_X
import Theorems.hex_9e.hex_44.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_exp
import Theorems.hex_fa.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_Van_const
import Theorems.hex_8f.hex_95.Thm_Formalism_L2_FormalSeriesBounds_Van_sub
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_4b.hex_00.Thm_Formalism_L2_FormalSeriesBounds_alongCv_repar
import Theorems.hex_80.hex_3f.Thm_P2M_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_mul_ge__92a579d41512
import Theorems.hex_f2.hex_37.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mul
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_d0.hex_14.Thm_ReciprocityTheory_PGsh_Up_MulStable_const
import Theorems.hex_1d.hex_1d.Thm_ReciprocityTheory_PGsh_Up_MulStable_mul
import Theorems.hex_e6.hex_f8.Thm_ReciprocityTheory_PGsh_Up_MulStable_pow
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open SelfConjCharts
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution : GenericPointUnitCongruence := by
  intro C _ _ V d I _ κ _ X hB hBi ζ hζ n hn z ε δ hz hε hδ hNR hδ1 N hN0 p q hp
  have hζint : V.Ge 0 ζ := V.ge_of_pow_eq_one V.l_prime.ne_zero hζ
  have hzk : ∀ (k : ℕ) (i : κ), PowerSeries.constantCoeff (PowerSeries.rescale (ζ ^ k) (z i)) = 0 ∧
      ∀ m, V.Ge 0 (PowerSeries.coeff m (PowerSeries.rescale (ζ ^ k) (z i))) := by
    intro k i
    refine ⟨?_, fun m => ?_⟩
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, (hz i).1, mul_zero]
    · rw [PowerSeries.coeff_rescale]
      exact ((hζint.pow k).pow m).mul_int ((hz i).2 m)
  have hεn : ∀ i, PowerSeries.constantCoeff (pw n ε i) = 0 ∧ ∀ m, V.Ge 0 (PowerSeries.coeff m (pw n ε i)) :=
    fun i => gen_pw hn (hε i)
  have hδN : ∀ i, PowerSeries.constantCoeff (pw N δ i) = 0 ∧ ∀ m, V.Ge 0 (PowerSeries.coeff m (pw N δ i)) :=
    fun i => gen_pw hN0 (hδ i)
  have hpt : ∀ f : PowerSeries C, (PowerSeries.constantCoeff f = 0 ∧ ∀ m, V.Ge 0 (PowerSeries.coeff m f)) →
      MvPowerSeries.constantCoeff (genL κ f) = 0 ∧ IntS V (genL κ f) := fun f hf =>
    ⟨gen_cc_psubst genS_cc hf.1, gen_intS_psubst genS_cc (gen_intS_X _) hf.2⟩

  have BI := (hBi (κ ⊕ Unit) V.l (fun k i => genL κ (PowerSeries.rescale (ζ ^ k) (z i)))
    (fun i => genL κ (pw n ε i)) (fun i => MvPowerSeries.X (Sum.inl i))
    (fun k i => hpt _ (hzk k i)) (fun i => hpt _ (hεn i)) (fun i => ⟨by simp, gen_intS_X _⟩) (by
      intro i
      have e1 : alongCv (pw n ε) (X.lg i) =
          PowerSeries.subst ((PowerSeries.X : PowerSeries C) ^ n) (alongCv ε (X.lg i)) :=
        alongCv_repar (fun i => (hε i).1) (by simp [hn.ne']) _
      have e2 : ∀ k, PowerSeries.rescale (ζ ^ k) (alongCv z (X.lg i)) =
          alongCv (fun i => PowerSeries.rescale (ζ ^ k) (z i)) (X.lg i) := by
        intro k
        simp only [PowerSeries.rescale_eq_subst]
        exact (alongCv_repar (fun i => (hz i).1) (by simp) _).symm
      rw [genL_alongCv (fun i => (hεn i).1), e1, hNR i, genL_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [genL_alongCv (fun i => (hzk k i).1), e2 k])).2
  set E : MvPowerSeries (κ ⊕ Unit) C :=
    ∑ k ∈ Finset.range V.l, hAt X (fun i => MvPowerSeries.X (Sum.inl i))
        (fun i => genL κ (PowerSeries.rescale (ζ ^ k) (z i))) -
      hAt X (fun i => MvPowerSeries.X (Sum.inl i)) (fun i => genL κ (pw n ε i)) with hEdef
  have hEV : Van (Set.range (Sum.inl : κ → κ ⊕ Unit)) E := by
    intro ν hν
    rw [hEdef, map_sub, map_sum,
      Finset.sum_eq_zero fun k _ => gen_van_hAt X hB.axis0 (fun i => (hpt _ (hzk k i)).1) ν hν,
      gen_van_hAt X hB.axis0 (fun i => (hpt _ (hεn i)).1) ν hν, sub_zero]
  have hΦ0 : ∀ s, MvPowerSeries.constantCoeff (genPhi N δ s) = 0 := by
    intro s
    cases s with
    | inl i => exact gen_cc_psubst (by simp) (hδN i).1
    | inr u => simp [genPhi]
  have hΦint : ∀ s, IntS V (genPhi N δ s) := by
    intro s
    cases s with
    | inl i => exact gen_intS_psubst (by simp) (gen_intS_X _) (hδN i).2
    | inr u => exact gen_intS_X _
  have hXc : ∀ i, MvPowerSeries.constantCoeff (MvPowerSeries.X (Sum.inl i) : MvPowerSeries (κ ⊕ Unit) C) = 0 :=
    fun i => by simp
  have hsE : MvPowerSeries.subst (genPhi N δ) E =
      ∑ k ∈ Finset.range V.l, HH X (pw N δ) (rc (ζ ^ k) z) - HH X (pw N δ) (pw n ε) := by
    rw [hEdef, ← MvPowerSeries.substAlgHom_apply (VP.hs hΦ0), map_sub, map_sum]
    simp only [MvPowerSeries.substAlgHom_apply]
    rw [hAt_subst X hXc (fun i => (hpt _ (hεn i)).1) hΦ0]
    refine congrArg₂ _ (Finset.sum_congr rfl fun k _ => ?_) ?_
    · rw [hAt_subst X hXc (fun i => (hpt _ (hzk k i)).1) hΦ0]
      simp only [VP.subst_X hΦ0, subst_genL hΦ0]
      rfl
    · simp only [VP.subst_X hΦ0, subst_genL hΦ0]
      rfl
  have hG : mvExp (∑ k ∈ Finset.range V.l, HH X (pw N δ) (rc (ζ ^ k) z) - HH X (pw N δ) (pw n ε)) - 1 =
      MvPowerSeries.subst (genPhi N δ) (mvExp E - 1) := by
    rw [← MvPowerSeries.substAlgHom_apply (VP.hs hΦ0), map_sub, map_one, MvPowerSeries.substAlgHom_apply,
      VP.subst_exp hΦ0 hEV.const, hsE]
  have hF : IntS V (mvExp E - 1) := fun μ => by
    rw [map_sub]
    exact (BI μ).sub (IntS.one μ)
  have hFV := gen_van_exp hEV
  rw [hG, MvPowerSeries.coeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero hΦ0)]
  refine finsum_induction (fun x => V.MM x) gen_mm_zero (fun _ _ => gen_mm_add) fun e => ?_
  rw [smul_eq_mul]
  by_cases h : ∀ s ∈ e.support, s ∉ Set.range (Sum.inl : κ → κ ⊕ Unit)
  · rw [hFV e h, zero_mul]
    exact gen_mm_zero
  · push Not at h
    obtain ⟨s0, hs0, i0, rfl⟩ := h
    have hp' : GenLow V N (e.prod fun s m => genPhi N δ s ^ m) := by
      unfold Finsupp.prod
      rw [← Finset.mul_prod_erase _ _ hs0]
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.1 hs0)
      dsimp only
      rw [hm, Nat.succ_eq_add_one, pow_succ', mul_assoc]
      exact (gen_low_inV hN0 (hδ i0).1 (hδ1 i0)).mul ((IntS.pow (hΦint _) m).mul
        (Finset.prod_induction _ (IntS V) (fun _ _ h1 h2 => h1.mul h2) IntS.one fun s _ => (hΦint s).pow _))
    exact MaximalIdealCongruence.mm_mul_ge' (hF e) (hp' _ (by simpa [ee] using hp))
end Formalism.L2.FormalSeriesBounds
