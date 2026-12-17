-- Prove2me | solution 1 for GlobalTheory.ConstLat.w_prime_pow_le_w_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:12:15.059586+00:00
-- url     : https://prove2.me/submissions/a68a0b2f-c819-413d-9295-ded73975229b

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_26.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationPowerBounds
import Theorems.hex_4a.hex_b9.Thm_GlobalTheory_ConstLat_w_prime_lt_one
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_69.hex_88.Thm_GlobalTheory_ConstLat_isNonarchimedean_w
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_66.hex_87.Thm_GlobalTheory_Toroidal_IsMonomial_nonneg
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_a7.hex_1e.Thm_GlobalTheory_VB_IsMaxSubDeg_nonneg
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConstLat
namespace GlobalTheory.ConstLat
theorem _root_.solution {F : Type} [Field F] [NumberField F] {p : ℕ} (hp : p.Prime) {v : HeightOneSpectrum (𝓞 F)}
    (hv : resP v = p) (e : Ext v) {n : ℕ} (hn : n ≠ 0) :
    e.w (p : AlgebraicClosure F) ^ n ≤ e.w (n : AlgebraicClosure F) := by
  have hna := isNonarchimedean_w e
  have hwp := w_prime_lt_one hv e
  set a := n.factorization p
  set m := n / p ^ a
  have hnm : p ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hcop : m.Coprime p := (Nat.coprime_ordCompl hp hn).symm

  have hm : e.w (m : AlgebraicClosure F) = 1 := by
    refine le_antisymm (hna.apply_natCast_le_one (n := m)) ?_
    have hg : ((Nat.gcd m p : ℕ) : ℤ) = m * Nat.gcdA m p + p * Nat.gcdB m p := Nat.gcd_eq_gcd_ab m p
    rw [hcop, Nat.cast_one] at hg
    have hg' : (1 : AlgebraicClosure F) = (m : AlgebraicClosure F) * ((Nat.gcdA m p : ℤ) : AlgebraicClosure F) +
        (p : AlgebraicClosure F) * ((Nat.gcdB m p : ℤ) : AlgebraicClosure F) := by
      have := congrArg (Int.cast (R := AlgebraicClosure F)) hg
      push_cast at this
      exact this
    have h1 : (1 : ℝ) ≤ max (e.w (m : AlgebraicClosure F)) (e.w (p : AlgebraicClosure F)) := by
      have := hna ((m : AlgebraicClosure F) * ((Nat.gcdA m p : ℤ) : AlgebraicClosure F))
        ((p : AlgebraicClosure F) * ((Nat.gcdB m p : ℤ) : AlgebraicClosure F))
      rw [← hg', map_one, map_mul, map_mul] at this
      refine this.trans (max_le_max ?_ ?_)
      · exact mul_le_of_le_one_right (e.w.nonneg _) hna.apply_intCast_le_one
      · exact mul_le_of_le_one_right (e.w.nonneg _) hna.apply_intCast_le_one
    rcases le_max_iff.1 h1 with h | h
    · exact h
    · exact absurd h (not_le.2 hwp)
  have ha : a ≤ n := by
    have h1 : a < p ^ a := Nat.lt_pow_self hp.one_lt
    have h2 : p ^ a ≤ n := Nat.ordProj_le p hn
    omega
  have hwn : e.w (n : AlgebraicClosure F) = e.w (p : AlgebraicClosure F) ^ a := by
    rw [← hnm, Nat.cast_mul, map_mul, hm, mul_one, Nat.cast_pow, map_pow]
  rw [hwn]
  exact pow_le_pow_of_le_one (e.w.nonneg _) hwp.le ha
end GlobalTheory.ConstLat
