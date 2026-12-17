-- Prove2me | solution 1 for GlobalTheory.FieldEnlarge.typePrimes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:52:19.173325+00:00
-- url     : https://prove2.me/submissions/78eec11a-2d71-469d-8469-91668c3c2ab6

import Mathlib
import Definitions.hex_78.hex_53.Def_Formalism_LocalRingCardinality_SpanPowerMembership_CodeRecordDiscriminantLevel
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_71.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDatumFieldContainment
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_4a.hex_43.Thm_GlobalTheory_ConvFE_jac
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_63.hex_ec.Thm_GlobalTheory_Mem_Pre_g_cond
import Theorems.hex_ef.hex_10.Thm_GlobalTheory_PerfectPairing_Val_mul_right
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldEnlarge
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
namespace GlobalTheory.FieldEnlarge
theorem _root_.solution (D : D7) : THyp D.host where
  cond := D.ntypes.g_cond
  bb := D.ntypes.BB_disj
  jac := fun k => by
    have h := D.ntypes.g_cond k
    have h4 : D.host.g k % (4 * D.host.d) = 1 % (4 * D.host.d) := by
      have hd : 4 * D.host.d ∣ D.host.QS * D.host.q * D.host.d :=
        Nat.mul_dvd_mul ((dvd_trans ⟨2 ^ D.R.e, by ring⟩ D.host.tower_dvd : 4 ∣ D.host.QS).mul_right _) dvd_rfl
      rw [← Nat.mod_mod_of_dvd _ hd, h]
    have h2 : D.host.g k % 2 = 1 := by
      have hd : 2 ∣ D.host.QS * D.host.q * D.host.d :=
        (((by norm_num : 2 ∣ 4).trans (dvd_trans ⟨2 ^ D.R.e, by ring⟩ D.host.tower_dvd : 4 ∣ D.host.QS)).mul_right _).mul_right _
      rw [← Nat.mod_mod_of_dvd _ hd, h]
    refine ⟨by omega, ?_⟩
    rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr h2), Int.natAbs_neg, Int.natAbs_natCast, h4]
    have := jacobiSym.mod_right (-(D.host.d : ℤ)) (odd_one (α := ℕ))
    rw [Int.natAbs_neg, Int.natAbs_natCast] at this
    rw [← this, jacobiSym.one_right]
end GlobalTheory.FieldEnlarge
