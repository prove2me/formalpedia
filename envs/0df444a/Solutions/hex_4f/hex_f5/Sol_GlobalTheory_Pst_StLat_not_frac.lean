-- Prove2me | solution 1 for GlobalTheory.Pst.StLat.not_frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:28:53.940556+00:00
-- url     : https://prove2.me/submissions/b85cef57-478a-4424-afb4-3c88d9f004e0

import Mathlib
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_e1.hex_33.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedShiftFixedRatioConstDomainStatement
import Definitions.hex_04.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsUnitOfStableLineStatement
import Definitions.hex_a9.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClosEqZeroOfMulMemStatement
import Definitions.hex_1d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KerPEqSpanBetaStatement
import Definitions.hex_61.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FilPEqSpanBetaDPowStatement
import Definitions.hex_8b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AinfAdjoinBetaImageDivBetaPowStatement
import Definitions.hex_69.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BetaImageDeRhamPlusDvdOfLAdicResiduesStatement
import Definitions.hex_12.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivPowerEnvelopeMemAinfAdjoinBetaStatement
import Definitions.hex_80.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AcrisMemBetaAdicClosureAinfAdjoinBetaStatement
import Definitions.hex_6d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogPeriodCongruenceBdrStatement
import Definitions.hex_31.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLogOnePlusKerThetaDeRhamPlusStatement
import Definitions.hex_0a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisLogTeichmullerRatioEqAddKummerStatement
import Definitions.hex_9c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsKummerFracCoboundaryFullGaloisStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_b5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KummerNotFrac
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b5.hex_4f.Thm_GlobalTheory_MemLoc_BdRDVR_core_dvr
import Theorems.hex_8c.hex_e0.Thm_GlobalTheory_MemLoc_bcris_eq_acris_localization_periodT_alt
import Theorems.hex_81.hex_80.Thm_GlobalTheory_T_acris_mem_betaAdicClosure_ainfAdjoinBeta
import Theorems.hex_b5.hex_5a.Thm_GlobalTheory_T_ainfAdjoinBetaImage_div_beta_pow
import Theorems.hex_42.hex_f4.Thm_GlobalTheory_T_betaImageDeRhamPlus_dvd_of_lAdic_residues
import Theorems.hex_1b.hex_aa.Thm_GlobalTheory_T_divPowerEnvelope_mem_ainfAdjoinBeta
import Theorems.hex_e7.hex_85.Thm_GlobalTheory_T_eq_zero_of_mem_clos_of_pow_mul_mul_mem_clos
import Theorems.hex_c6.hex_39.Thm_GlobalTheory_T_filP_eq_span_betaD_pow_of_kerP_eq_span_beta
import Theorems.hex_a0.hex_57.Thm_GlobalTheory_T_kerP_eq_span_beta_of_untilt_eq
import Theorems.hex_be.hex_d1.Thm_GlobalTheory_T_log_period_congruence_bdr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial GlobalTheory.Pst GlobalTheory.MemLoc GlobalTheory.Pst.StLat GlobalTheory.Pst.NoLog
open scoped Formalism.Per
open GlobalTheory GlobalTheory.Pst
namespace GlobalTheory.Pst
namespace StLat
theorem _root_.solution (l : ℕ) [Fact l.Prime] (Co : Core l) (ϖ : Per.Fl l)
    (hϖ : ϖ.untilt = ((l : ℕ) : Per.OC l)) (u : Per.BdRp l) (hu : IsLogP (beta ϖ) u) (x y : Per.Bcris l)
    (hx : Co.ι x ≠ 0) : Co.ι y ≠ Co.ι x * algebraMap (Per.BdRp l) (Per.BdR l) u := by
  intro h
  obtain ⟨hdom, hdvr, hmax, hmaxθ, -, hfilt, hfr⟩ := BdRDVR.core_dvr l Co
  have hker := GlobalTheory.T.kerP_eq_span_beta_of_untilt_eq l ϖ hϖ
  have hfil := GlobalTheory.T.filP_eq_span_betaD_pow_of_kerP_eq_span_beta l Co ϖ hker
  have hinjD : Function.Injective (algebraMap (Per.BdRp l) (Per.BdR l)) := IsFractionRing.injective _ _
  have hβ0 : betaD ϖ ≠ 0 := by
    intro h0
    apply IsDiscreteValuationRing.not_a_field (Per.BdRp l)
    rw [hmax, ← pow_one (Co.j Co.t), ← hfilt 1, hfil 1, h0, pow_one, Ideal.span_singleton_eq_bot]
  have hsep : ∀ z : Per.BdRp l, (∀ n : ℕ, betaD ϖ ^ n ∣ z) → z = 0 := by
    intro z hz
    have hne : Ideal.span {betaD ϖ} ≠ ⊤ := by
      rw [← pow_one (betaD ϖ), ← hfil 1, hfilt 1, pow_one, ← hmax]
      exact (IsLocalRing.maximalIdeal.isMaximal (Per.BdRp l)).ne_top
    have h1 : z ∈ ⨅ n : ℕ, Ideal.span {betaD ϖ} ^ n := by
      refine (Submodule.mem_iInf _).2 fun n => ?_
      rw [Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton.2 (hz n)
    rwa [Ideal.iInf_pow_eq_bot_of_isDomain _ hne, Ideal.mem_bot] at h1
  obtain ⟨r, ax, hax⟩ := bcris_eq_acris_localization_periodT_alt l Co x
  obtain ⟨r', ay, hay⟩ := bcris_eq_acris_localization_periodT_alt l Co y
  set tt := algebraMap (Per.Acris l) (Per.Bcris l) Co.t with htt
  have e1 : algebraMap (Per.Acris l) (Per.Bcris l) (ax * Co.t ^ r') = x * tt ^ (r + r') := by
    rw [map_mul, map_pow, ← hax, pow_add]; ring
  have e2 : algebraMap (Per.Acris l) (Per.Bcris l) (ay * Co.t ^ r) = y * tt ^ (r + r') := by
    rw [map_mul, map_pow, ← hay, pow_add]; ring
  have e3 : Co.j (ay * Co.t ^ r) = Co.j (ax * Co.t ^ r') * u := by
    apply hinjD
    rw [map_mul (algebraMap (Per.BdRp l) (Per.BdR l)), ← Co.ι_j, ← Co.ι_j, e1, e2, map_mul Co.ι, map_mul Co.ι, h]
    ring
  have hA := GlobalTheory.T.acris_mem_betaAdicClosure_ainfAdjoinBeta l Co.j Co.j_cris ϖ (GlobalTheory.T.divPowerEnvelope_mem_ainfAdjoinBeta l ϖ hϖ) hfil
  have hz := GlobalTheory.T.eq_zero_of_mem_clos_of_pow_mul_mul_mem_clos l (Fact.out : l.Prime) (isUnit_l_BdRp l) (betaD ϖ) hβ0 hsep (Sg ϖ)
    (GlobalTheory.T.ainfAdjoinBetaImage_div_beta_pow l ϖ hϖ hker hfil) (GlobalTheory.T.betaImageDeRhamPlus_dvd_of_lAdic_residues l ϖ hker hfil) u
    (GlobalTheory.T.log_period_congruence_bdr l ϖ hker hfil u hu) (Co.j (ax * Co.t ^ r')) 0 (hA _) (by
      rw [pow_zero, one_mul, ← e3]; exact hA _)
  have hz2 : Co.ι (x * tt ^ (r + r')) = 0 := by
    rw [← e1, Co.ι_j, hz, map_zero]
  have htne : Co.ι tt ≠ 0 := by
    rw [htt, Co.ι_j]
    intro h0
    have h3 : Co.j Co.t = 0 := hinjD (h0.trans (map_zero _).symm)
    apply IsDiscreteValuationRing.not_a_field (Per.BdRp l)
    rw [hmax, h3, Ideal.span_singleton_eq_bot]
  haveI : IsDomain (Per.BdR l) := IsFractionRing.isDomain (Per.BdRp l)
  rw [map_mul, map_pow] at hz2
  exact mul_ne_zero hx (pow_ne_zero _ htne) hz2
end StLat
end GlobalTheory.Pst
