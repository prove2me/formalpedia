-- Prove2me | solution 1 for Formalism.MainNotions.WeightDegreeSizes.jsz_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:17:03.240571+00:00
-- url     : https://prove2.me/submissions/05103897-8e26-484b-a6d5-43fb66597505

import Mathlib
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_e2.hex_68.Def_Formalism_SharpRestriction_Divisibility_JumpSets
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Theorems.hex_97.hex_dc.Thm_Formalism_MainNotions_WeightDegreeSizes_x_pos
import Theorems.hex_53.hex_be.Thm_Formalism_MainNotions_WeightDegreeSizes_B_zero_shape_eq_index
import Theorems.hex_ae.hex_d8.Thm_Formalism_MainNotions_WeightDegreeSizes_Nc_nonneg
import Theorems.hex_7a.hex_b7.Thm_Formalism_MainNotions_WeightDegreeSizes_b_pos
import Theorems.hex_0c.hex_ff.Thm_Formalism_MainNotions_WeightDegreeSizes_card_T2_le_degree
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WeightDegreeSizes
open Formalism.BasicNotions Formalism.BasicNotions.DV
variable (D : D7)
namespace Formalism.MainNotions.WeightDegreeSizes
theorem _root_.solution (L : SizeData₂ D) {CJ : ℝ} (A : ℝ) (hCJ : 0 ≤ CJ) :
    ExponentSumSize D L CJ A (CJ + |A|) 1 := by
  have hx := x_pos D L
  have hb := b_pos D L
  have hP : 1 ≤ L.sc.x ^ L.sc.eps := Real.one_le_rpow L.sc.one_lt_alt.le L.sc.eps_pos.le
  have hf : (1 : ℝ) ≤ (D.R.f : ℝ) := by
    have : 1 ≤ D.R.f := by
      have := D.R.ord_pos
      unfold Ranks.f Ranks.n; omega
    exact_mod_cast this
  have hm : (1 : ℝ) ≤ (D.R.m : ℝ) := by
    have := D.R.two_le_m
    exact_mod_cast (by omega : 1 ≤ D.R.m)
  have hT := card_T2_le_degree D
  unfold ExponentSumSize JB
  rw [one_mul]
  have e2 : L.sc.x ^ (2 * L.sc.eps) = L.sc.x ^ L.sc.eps * L.sc.x ^ L.sc.eps := by
    rw [← Real.rpow_add hx]; ring_nf
  set P := L.sc.x ^ L.sc.eps with hPdef
  have s1 : CJ * (D.host.T2.card : ℝ) * (D.R.m : ℝ) * L.sc.b * L.sc.x ^ (2 * L.sc.eps) ≤ CJ * P * L.B0 := by
    rw [e2, B_zero_shape_eq_index, ← hPdef]
    have : CJ * (D.host.T2.card : ℝ) * (D.R.m : ℝ) * L.sc.b * (P * P) ≤ CJ * (D.R.f : ℝ) * (D.R.m : ℝ) * L.sc.b * (P * P) := by
      gcongr
    linarith [this, (by ring : CJ * (D.R.f : ℝ) * (D.R.m : ℝ) * L.sc.b * (P * P) = CJ * P * ((D.R.f : ℝ) * D.R.m * L.sc.b * P))]
  have hmb : 0 ≤ (D.R.m : ℝ) * L.sc.b := by positivity
  have s2 : A * (D.R.m : ℝ) * L.sc.b ≤ |A| * ((D.R.m : ℝ) * L.sc.b) := by
    have := mul_le_mul_of_nonneg_right (le_abs_self A) hmb
    linarith
  have s3 : (D.R.m : ℝ) * L.sc.b ≤ P * L.B0 := by
    rw [B_zero_shape_eq_index, ← hPdef]
    have h1 : (1 : ℝ) ≤ P * ((D.R.f : ℝ) * P) := by nlinarith
    have := mul_le_mul_of_nonneg_right h1 hmb
    nlinarith
  have s4 : |A| * ((D.R.m : ℝ) * L.sc.b) ≤ |A| * (P * L.B0) := mul_le_mul_of_nonneg_left s3 (abs_nonneg A)
  have hB0 : 0 ≤ L.B0 := by rw [B_zero_shape_eq_index]; positivity
  have s5 : (CJ + |A|) * P * L.B0 ≤ (CJ + |A|) * P * (L.B0 + L.Nc) := by
    have := Nc_nonneg D L
    have h6 : 0 ≤ (CJ + |A|) * P := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) h6
  nlinarith
end Formalism.MainNotions.WeightDegreeSizes
