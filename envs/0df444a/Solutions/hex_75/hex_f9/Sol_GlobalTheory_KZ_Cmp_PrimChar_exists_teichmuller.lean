-- Prove2me | solution 1 for GlobalTheory.KZ.Cmp.PrimChar.exists_teichmuller
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T17:53:19.166915+00:00
-- url     : https://prove2.me/submissions/de480257-9916-4398-9ee1-846e8f6f4365

import Mathlib
import Definitions.hex_5b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ChSumSubCMul
import Definitions.hex_0e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubOnePowThreeLe
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SeriesEqZeroOfValsTendstoZero
import Definitions.hex_79.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormPowSubPowLtOneOfUltra
import Definitions.hex_03.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimitiveCharacterTwist
import Theorems.hex_c6.hex_5a.Thm_GlobalTheory_KZ_Cmp_PrimChar_norm_sub_lt_one_trans
import Theorems.hex_6c.hex_fd.Thm_GlobalTheory_KZ_Cmp_PrimChar_norm_eq_one_of_pow
import Theorems.hex_0c.hex_a1.Thm_GlobalTheory_KZ_Cmp_PrimChar_norm_pow_sub_pow_lt_one
import Theorems.hex_98.hex_b9.Thm_GlobalTheory_KZ_Cmp_PrimChar_norm_natCast_sub_lt_one
import Theorems.hex_9c.hex_bb.Thm_GlobalTheory_KZ_Cmp_PrimChar_exists_root_close
import Theorems.hex_2c.hex_c1.Thm_Formalism_BehrendSets_Ord_card_units
import Theorems.hex_8b.hex_0a.Thm_Formalism_ELL_FormalGroupPointsTorsion_two_le
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_79.hex_49.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_val_one
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_da.hex_74.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_val_one
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_ee.hex_fc.Thm_Formalism_L2_Th1_D_FormalExponential_norm_eq_one_of_pow
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_5d.hex_d7.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_card_units
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_bb.hex_ab.Thm_GlobalTheory_AdelicFrame_exists_generator
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_8b.hex_dc.Thm_GlobalTheory_AnalyticHom_val_one
import Theorems.hex_96.hex_2a.Thm_GlobalTheory_CMCurveCompare_exists_generator
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockSumMultiplicities_SecondTwistCrystallineSmall_le
import Theorems.hex_53.hex_fe.Thm_GlobalTheory_IndivisibleSection_exists_generator
import Theorems.hex_cc.hex_71.Thm_GlobalTheory_KZ_CoefVal_norm_eq_one_of_pow
import Theorems.hex_cd.hex_fc.Thm_GlobalTheory_KeyOnPol_exists_generator
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_da.hex_4d.Thm_GlobalTheory_PowerDifferenceNorm_norm_pow_sub_pow_lt_one
import Theorems.hex_92.hex_6a.Thm_GlobalTheory_PtCore_EpsAll_exists_generator
import Theorems.hex_f7.hex_a0.Thm_GlobalTheory_ResidueExtension_exists_generator
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_d6.hex_dd.Thm_GlobalTheory_SelfDualGenus_exists_generator
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_3a.hex_3e.Thm_GlobalTheory_TameKummer_exists_generator
import Theorems.hex_36.hex_ef.Thm_GlobalTheory_ThetaLocal_exists_generator
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_88.hex_4b.Thm_PI_LocMassTypW_SD_ext
import Theorems.hex_94.hex_d6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_ext
import Theorems.hex_6c.hex_e2.Thm_PI_VolStabSW_HasDens_le
import Theorems.hex_a4.hex_0e.Thm_PI_VolStabS_HasDens_le
import Theorems.hex_0f.hex_8d.Thm_PI_VolStabW_HasDens_le
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_cd.hex_93.Thm_WlocSk_HM_Grp_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ PowerSeries GlobalTheory.KZ.Cmp
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.Cmp GlobalTheory.KZ.Cmp.PrimChar
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.KZ.Cmp.PrimChar
theorem _root_.solution : ∃ ω : (ZMod l)ˣ →* (Qbar l)ˣ,
    ∀ x : (ZMod l)ˣ, ‖(ω x : Qbar l) - ((x : ZMod l).val : Qbar l)‖ < 1 := by
  have hl : l.Prime := Fact.out
  have hl1 : l - 1 ≠ 0 := by have := hl.two_le; omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod l)ˣ)
  have hord : orderOf g = l - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have h0 : ‖(((g : ZMod l).val : ℕ) : Qbar l) ^ (l - 1) - 1‖ < 1 := by
    have := norm_natCast_sub_lt_one (l := l) (a := (g : ZMod l).val ^ (l - 1)) (b := 1) (by
      push_cast
      rw [ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val, ZMod.units_pow_card_sub_one_eq_one, Units.val_one])
    exact_mod_cast this
  obtain ⟨w, hw, hwg⟩ := exists_root_close hl1 h0
  let w' : (Qbar l)ˣ := Units.ofPowEqOne w (l - 1) hw hl1
  have hw' : (w' : Qbar l) = w := rfl
  have hdvd : orderOf w' ∣ orderOf g := by
    rw [hord]
    apply orderOf_dvd_of_pow_eq_one
    ext
    rw [Units.val_pow_eq_pow_val, hw', hw, Units.val_one]
  refine ⟨monoidHomOfForallMemZpowers hg hdvd, fun x => ?_⟩
  obtain ⟨j, rfl⟩ := (mem_powers_iff_mem_zpowers.2 (hg x))
  rw [map_pow, monoidHomOfForallMemZpowers_apply_gen, Units.val_pow_eq_pow_val, hw']
  refine norm_sub_lt_one_trans (norm_pow_sub_pow_lt_one (norm_eq_one_of_pow hl1 hw).le
    (IsUltrametricDist.norm_natCast_le_one _ _) hwg j) ?_
  have := norm_natCast_sub_lt_one (l := l) (a := (g : ZMod l).val ^ j) (b := ((g ^ j : (ZMod l)ˣ) : ZMod l).val) (by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val])
  exact_mod_cast this
end GlobalTheory.KZ.Cmp.PrimChar
