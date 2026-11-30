-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.TToolAlg_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:16:52.063064+00:00
-- url     : https://prove2.me/submissions/9c8b50c4-6899-4cfd-b114-ab8f66778df9

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Theorems.hex_8f.hex_51.Thm_Formalism_MainNotions_CrystallineLiftingInputs_span_pair_mono_left
import Theorems.hex_b0.hex_21.Thm_Formalism_MainNotions_CrystallineLiftingInputs_rem_M
import Theorems.hex_98.hex_81.Thm_Formalism_MainNotions_CrystallineLiftingInputs_rem_2
import Theorems.hex_d9.hex_07.Thm_Formalism_MainNotions_CrystallineLiftingInputs_C_pow_dvd
import Theorems.hex_17.hex_ac.Thm_Formalism_MainNotions_CrystallineLiftingInputs_nat_le_of_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_59.hex_bc.Thm_Formalism_TruncatedSeriesCounting_X_pX_conditions
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs
open Formalism.BasicNotions
namespace Formalism.MainNotions.CrystallineLiftingInputs
theorem _root_.solution : TToolAlg := by
  refine ⟨?_, ?_⟩
  · intro O _ _ _ l hlp ϖ e _ _ hass u₁ u₂ u ε _ _ _ _ y X M η t
    have hl : 1 ≤ l := hlp.out.one_lt.le
    have hC : (PowerSeries.C (l : O) : PowerSeries O) = ((l : ℕ) : PowerSeries O) := by simp
    rw [hC]
    refine ⟨?_, ?_, ?_⟩
    · intro ht
      have htc : t ≤ e * (l * y - X) := nat_le_of_real ht (by
        have : ((l * y : ℕ) : ℝ) ≤ ((l * y - X : ℕ) : ℝ) + X := by
          exact_mod_cast (by omega : l * y ≤ (l * y - X) + X)
        push_cast at this ⊢; linarith)
      have e1 : (u₁ * PowerSeries.X * (PowerSeries.X + ((l : ℕ) : PowerSeries O)) ^ (l - 1)) ^ y =
          u₁ ^ y * (PowerSeries.X * (PowerSeries.X + ((l : ℕ) : PowerSeries O)) ^ (l - 1)) ^ y := by
        rw [← mul_pow]; ring
      rw [e1]
      by_cases hle : X ≤ l * y
      · have hR := Formalism.TruncatedSeriesCounting.X.pX_conditions.2.2.1 (PowerSeries O) l hl PowerSeries.X y X (l * y - X)
          (by omega)
        exact Ideal.mul_mem_left _ _ (span_pair_mono_left (C_pow_dvd hass htc) hR)
      · have h0 : l * y - X = 0 := by omega
        have ht0 : t = 0 := by rw [h0] at htc; omega
        subst ht0
        have : (1 : PowerSeries O) ∈ Ideal.span {PowerSeries.C (ϖ ^ 0),
            PowerSeries.X * (PowerSeries.X + ((l : ℕ) : PowerSeries O)) ^ X} :=
          Ideal.subset_span (by simp)
        rw [(Ideal.eq_top_iff_one _).2 this]; trivial
    · intro ht
      have hR := rem_M (R := PowerSeries O) l hl PowerSeries.X y M η (l * y - η - M)
      have htc : t ≤ e * (l * y - η - M) := nat_le_of_real ht (by
        have : ((l * y : ℕ) : ℝ) ≤ ((l * y - η - M : ℕ) : ℝ) + η + M := by
          exact_mod_cast (by omega : l * y ≤ (l * y - η - M) + η + M)
        push_cast at this ⊢; linarith)
      have e1 : (u₁ * PowerSeries.X * (PowerSeries.X + ((l : ℕ) : PowerSeries O)) ^ (l - 1)) ^ y =
          u₁ ^ y * (PowerSeries.X * (PowerSeries.X + ((l : ℕ) : PowerSeries O)) ^ (l - 1)) ^ y := by
        rw [← mul_pow]; ring
      rw [e1]
      by_cases hle : η + M ≤ l * y
      · exact Ideal.mul_mem_left _ _ (span_pair_mono_left (C_pow_dvd hass htc) (hR (by omega)))
      · have h0 : l * y - η - M = 0 := by omega
        have ht0 : t = 0 := by rw [h0] at htc; omega
        subst ht0
        have : (1 : PowerSeries O) ∈ Ideal.span {PowerSeries.C (ϖ ^ 0),
            PowerSeries.X ^ M * (PowerSeries.X + ((l : ℕ) : PowerSeries O)) ^ η} :=
          Ideal.subset_span (by simp)
        rw [(Ideal.eq_top_iff_one _).2 this]; trivial
    · intro ht
      set c : ℕ := (l - 1) * y - (X - 1) / l with hcdef
      have htc : t ≤ e * c := nat_le_of_real ht (by
        have hlpos : (0 : ℝ) < l := by exact_mod_cast hl
        have h1 : (l - 1) * y ≤ c + (X - 1) / l := by omega
        have h2 : (((X - 1) / l : ℕ) : ℝ) ≤ (X : ℝ) / l := by
          have : (((X - 1) / l : ℕ) : ℝ) ≤ ((X - 1 : ℕ) : ℝ) / l := Nat.cast_div_le
          have h3 : ((X - 1 : ℕ) : ℝ) ≤ X := by exact_mod_cast Nat.sub_le X 1
          exact this.trans (div_le_div_of_nonneg_right h3 hlpos.le)
        have h4 : (((l - 1) * y : ℕ) : ℝ) ≤ (c : ℝ) + (((X - 1) / l : ℕ) : ℝ) := by exact_mod_cast h1
        have h5 : (((l - 1) * y : ℕ) : ℝ) = ((l : ℝ) - 1) * y := by
          rw [Nat.cast_mul, Nat.cast_sub hl, Nat.cast_one]
        linarith)
      have e1 : (u₂ * PowerSeries.X * (PowerSeries.X + ((l : ℕ) : PowerSeries O)) ^ (l - 1) *
          (u * (PowerSeries.X + ((l : ℕ) : PowerSeries O)) ^ l + ((l : ℕ) : PowerSeries O) * ε)
            ^ (l - 1)) ^ y =
          u₂ ^ y * (PowerSeries.X * (PowerSeries.X + ((l : ℕ) : PowerSeries O)) ^ (l - 1) *
          (u * (PowerSeries.X + ((l : ℕ) : PowerSeries O)) ^ l + ((l : ℕ) : PowerSeries O) * ε)
            ^ (l - 1)) ^ y := by
        rw [← mul_pow]; ring
      rw [e1]
      rcases Nat.eq_zero_or_pos y with rfl | hy
      · have ht0 : t = 0 := by
          have : c = 0 := by simp [hcdef]
          rw [this] at htc; omega
        subst ht0
        have : (1 : PowerSeries O) ∈ Ideal.span {PowerSeries.C (ϖ ^ 0),
            PowerSeries.X * (PowerSeries.X + ((l : ℕ) : PowerSeries O)) ^ X} :=
          Ideal.subset_span (by simp)
        rw [(Ideal.eq_top_iff_one _).2 this]; trivial
      · by_cases hle : (X - 1) / l ≤ (l - 1) * y
        · exact Ideal.mul_mem_left _ _ (span_pair_mono_left (C_pow_dvd hass htc)
            (rem_2 l hl PowerSeries.X _ u ε y X c hy (by omega)))
        · have ht0 : t = 0 := by
            have : c = 0 := by omega
            rw [this] at htc; omega
          subst ht0
          have : (1 : PowerSeries O) ∈ Ideal.span {PowerSeries.C (ϖ ^ 0),
              PowerSeries.X * (PowerSeries.X + ((l : ℕ) : PowerSeries O)) ^ X} :=
            Ideal.subset_span (by simp)
          rw [(Ideal.eq_top_iff_one _).2 this]; trivial
  · intro l y X M η hl
    exact Formalism.TruncatedSeriesCounting.X.pX_conditions.2.1 l (by omega) y X M η
end Formalism.MainNotions.CrystallineLiftingInputs
