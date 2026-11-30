-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.ramShareF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:08:43.100664+00:00
-- url     : https://prove2.me/submissions/c733d023-b1c6-43f9-9cd7-85fe62792d16

import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_76.hex_2f.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_OneLeThresholdMulPowers
import Definitions.hex_39.hex_f3.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_WeightedSlopeExcessDecomposition
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_c1.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_ZetaZeroFreeRegion
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_be.hex_ca.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_a0.hex_41.Def_Development_AutomorphicArithmetic_ConductorsKronecker_kronecker
import Definitions.hex_d8.hex_0b.Def_Development_AutomorphicArithmetic_ConductorsKronecker_RecSurj
import Definitions.hex_ee.hex_30.Def_Development_AutomorphicArithmetic_ConductorsKronecker_InertiaD
import Definitions.hex_c9.hex_1d.Def_Development_AutomorphicArithmetic_ConductorsKronecker_ChCond
import Definitions.hex_e5.hex_5a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_IsInertIff
import Definitions.hex_88.hex_cb.Def_Development_AutomorphicArithmetic_PrimitiveCosets_hostFactsS
import Definitions.hex_66.hex_ea.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_ChBalance
import Definitions.hex_c6.hex_df.Def_Lemmata_GeneralBFactLeftBisAlt_Imports
import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Theorems.hex_b2.hex_6f.Thm_Formalism_MainNotions_Lnk_ramShare_at_of
import Theorems.hex_5d.hex_3c.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_b0
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_32.hex_f8.Thm_Formalism_MainNotions_Lnk_ev_pow_le_exp
import Theorems.hex_72.hex_7d.Thm_Formalism_MainNotions_Lnk_fam_eps_pos
import Theorems.hex_ec.hex_5e.Thm_Formalism_MainNotions_Lnk_winC
import Theorems.hex_bf.hex_0e.Thm_P2M_UpperTheory_Comparison__hostFactsS_fb5313d5199c
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField
import Theorems.hex_ca.hex_80.Thm_UpperTheory_GL_kronecker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.HN Formalism.LFunctionChainParameters.MatrixLatticeEstimates NumberField Matrix Module
namespace Formalism.MainNotions.Lnk
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (hTu : TuSize Fm) (hR : RamRankF Fm) : RamShareF Fm := by
  have heps := fam_eps_pos Fm
  obtain ⟨a0, hTu⟩ := hTu
  obtain ⟨a1, hR⟩ := hR
  obtain ⟨a2, hev⟩ := ev_pow_le_exp (1 / 2) eps 6 (by norm_num) heps
  have hδ : 0 < 7 * eps / 8 := by positivity
  refine ⟨Fm.x1 + 3 + |a0| + |a1| + |a2| + (4 : ℝ) ^ (1 / (7 * eps / 8)), fun x hx i => ?_⟩
  have hpos := Fm.one_lt_family_threshold
  have h4p : (0 : ℝ) < (4 : ℝ) ^ (1 / (7 * eps / 8)) := Real.rpow_pos_of_pos (by norm_num) _
  have b0 := abs_nonneg a0
  have b1 := abs_nonneg a1
  have b2 := abs_nonneg a2
  have hx1 : Fm.x1 < x := by linarith
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have e0' : x ≥ a0 := by linarith [le_abs_self a0]
  have e1' : x ≥ a1 := by linarith [le_abs_self a1]
  have e2' : x ≥ a2 := by linarith [le_abs_self a2]
  have e3' : (4 : ℝ) ^ (1 / (7 * eps / 8)) ≤ x := by linarith
  have hsx : (Fm.L x i).sc.x = x := Fm.L_x x i hx1
  have hse : (Fm.L x i).sc.eps = eps := Fm.L_eps x i
  have hb : (Fm.L x i).sc.b = Real.exp (x ^ eps) := by
    show Real.exp ((Fm.L x i).sc.x ^ (Fm.L x i).sc.eps) = _
    rw [hsx, hse]
  have hxe : 1 ≤ x ^ eps := Real.one_le_rpow (by linarith) heps.le

  have h4 : (4 : ℝ) ≤ x ^ (7 * eps / 8) := by
    calc (4 : ℝ) = ((4 : ℝ) ^ (1 / (7 * eps / 8))) ^ (7 * eps / 8) := by
          rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hδ.ne', Real.rpow_one]
      _ ≤ x ^ (7 * eps / 8) := Real.rpow_le_rpow h4p.le e3' hδ.le
  have hsplit : x ^ eps = x ^ (eps / 8) * x ^ (7 * eps / 8) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have hd0 : 0 < x ^ (eps / 8) := Real.rpow_pos_of_pos hx0 _
  have h4x : 4 * x ^ (eps / 8) ≤ x ^ eps := by
    rw [hsplit]; nlinarith
  have hb3 : 3 ≤ (Fm.L x i).sc.b := by
    rw [hb]
    have h1 : x ^ eps + 1 ≤ Real.exp (x ^ eps) := Real.add_one_le_exp _
    have h2 : (4 : ℝ) ≤ x ^ eps := by
      have : 1 ≤ x ^ (eps / 8) := Real.one_le_rpow (by linarith) (by positivity)
      linarith
    linarith
  have hb0 : 0 < (Fm.L x i).sc.b := by linarith
  have hf : (2 : ℝ) * ((Fm.D x i).R.f : ℝ) ≤ Real.exp (1 / 2 * x ^ eps) := by
    have hk : ((Fm.D x i).R.k : ℝ) ≤ x ^ (5 : ℝ) := by
      have := winC (L := Fm.L x i) (Fm.sizes x hx1 i).2.2.1
      rwa [hsx] at this
    have hfk : ((Fm.D x i).R.f : ℝ) ≤ ((Fm.D x i).R.k : ℝ) := by exact_mod_cast (Fm.D x i).R.f_le_k
    have h6 : x ^ (6 : ℝ) = x ^ (5 : ℝ) * x := by
      rw [show (6 : ℝ) = 5 + 1 by norm_num, Real.rpow_add hx0, Real.rpow_one]
    have h5p : 0 < x ^ (5 : ℝ) := Real.rpow_pos_of_pos hx0 _
    have := hev x e2' (by linarith)
    rw [h6] at this
    nlinarith
  refine ⟨2 * ((Fm.D x i).R.f : ℝ) / (Fm.L x i).sc.b, by positivity, ?_,
    ramShare_at_of (Fm.L x i) (hTu x e0' i).1 (hR x e1' i) hb3⟩
  have hE0 : 0 ≤ Real.exp (-(x ^ (eps / 8))) := (Real.exp_pos _).le
  rw [← Real.sqrt_sq hE0]
  apply Real.sqrt_le_sqrt
  rw [div_le_iff₀ hb0, hb, sq, ← Real.exp_add, ← Real.exp_add]
  refine le_trans hf (Real.exp_le_exp.mpr ?_)
  linarith
end Formalism.MainNotions.Lnk
