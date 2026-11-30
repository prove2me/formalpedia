-- Prove2me | solution 1 for Formalism.MainNotions.G.sizes_bound_of_log_estimates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:28:07.999208+00:00
-- url     : https://prove2.me/submissions/5c712c4c-fe4f-4e61-bf44-d27e1e8fdd3e

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4a.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities
import Definitions.hex_8a.hex_4f.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths
import Definitions.hex_b6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_18.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_93.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ProofLW
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_ab.hex_63.Def_Development_AutomorphicArithmetic_OrbitLabellings_GalEArithFrobEqIotaHP
import Definitions.hex_49.hex_5e.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_SplitLow
import Definitions.hex_a4.hex_eb.Def_Lemmata_GeneralBFactUpperBis_Imports
import Definitions.hex_47.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCountTheoremWithConstants
import Theorems.hex_b5.hex_1f.Thm_Formalism_GM_GammaExpansion_IsPD_congr
import Theorems.hex_8b.hex_b2.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_congr
import Theorems.hex_e8.hex_f5.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_congr
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_37.hex_a2.Thm_Formalism_MainNotions_G_TopChoiceBounds_one_le_log_of_three_le_bis
import Theorems.hex_bc.hex_75.Thm_Formalism_MainNotions_PlaneGram_Slope_congr
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.G
variable {D : D7} {L : SizeData₂ D}
open Formalism.BasicNotions
namespace Formalism.MainNotions.G
theorem _root_.solution (K : Consts) (δ Ce : ℝ) (hLa : 0 < K.La) (hCe : 0 < Ce) (hx3 : 3 ≤ L.sc.x)
    (hG : (Gp L.sc : ℝ) ≤ Ce * Real.log L.sc.x / L.sc.delta1) (hN : (N1 L.sc : ℝ) ≤ Ce * Real.log L.sc.x)
    (hk : (D.R.k : ℝ) ≤ L.sc.x ^ (6 : ℝ))
    (hbig : (2 * K.La * Ce ^ 2 + 38 * Ce + 1 / K.La) * Real.log L.sc.x ^ 3 ≤ L.sc.x ^ δ) :
    AuxBlock8.adm5 D L K δ := by
  set x := L.sc.x with hx
  set e := L.sc.eps with he
  set l := Real.log x with hl
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hl1 : 1 ≤ l := TopChoiceBounds.one_le_log_of_three_le_bis hx3
  have he0 : 0 < e := L.sc.eps_pos
  set xe := x ^ e with hxe
  set xd := x ^ δ with hxd
  have hxe1 : 1 ≤ xe := Real.one_le_rpow hx1 he0.le
  have hxd0 : 0 < xd := Real.rpow_pos_of_pos hx0 _
  have hl2 : l ^ 2 ≤ l ^ 3 := pow_le_pow_right₀ hl1 (by norm_num)
  have hl13 : l ≤ l ^ 3 := by
    calc l = l ^ 1 := (pow_one l).symm
      _ ≤ l ^ 3 := pow_le_pow_right₀ hl1 (by norm_num)
  have hl3 : 1 ≤ l ^ 3 := one_le_pow₀ hl1
  have hinv : 0 < 1 / K.La := by positivity
  have hA : 2 * K.La * Ce ^ 2 * l ^ 3 ≤ xd := by
    have : 0 ≤ (38 * Ce + 1 / K.La) * l ^ 3 := by positivity
    nlinarith
  have hB : 38 * Ce * l ^ 3 ≤ xd := by
    have : 0 ≤ (2 * K.La * Ce ^ 2 + 1 / K.La) * l ^ 3 := by positivity
    nlinarith
  have hC : 1 / K.La ≤ xd := by
    have h1 : 0 ≤ (2 * K.La * Ce ^ 2 + 38 * Ce) * l ^ 3 := by positivity
    have h2 : 1 / K.La ≤ 1 / K.La * l ^ 3 := le_mul_of_one_le_right hinv.le hl3
    nlinarith
  have hloga : Real.log L.sc.a = l + xe := by
    unfold Scale.a Scale.b Scale.L
    rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hN1 : (1 : ℝ) ≤ (N1 L.sc : ℝ) := by
    have : 1 ≤ N1 L.sc := by unfold N1 orbitWindowCount; omega
    exact_mod_cast this
  have hd1 : 1 / L.sc.delta1 = x ^ (e / 8) := by
    unfold Scale.delta1
    rw [Real.rpow_neg hx0.le, one_div, inv_inv]
  have hx8 : 0 < x ^ (e / 8) := Real.rpow_pos_of_pos hx0 _
  have hG' : (Gp L.sc : ℝ) ≤ Ce * l * x ^ (e / 8) := by
    rw [← hd1, mul_one_div]; exact hG
  refine ⟨?_, ?_, fun p hp => ⟨fun hp0 => ?_, fun hpX => ?_⟩⟩
  · rw [Real.rpow_sub hx0, div_le_iff₀ hxd0]
    unfold La
    rw [hloga]
    have h1 : 1 ≤ K.La * xd := by
      rw [div_le_iff₀ hLa] at hC
      linarith
    have h2 : (1 : ℝ) ≤ (N1 L.sc : ℝ) ^ 2 := one_le_pow₀ hN1
    have h3 : xe ≤ (N1 L.sc : ℝ) ^ 2 * (l + xe) := by nlinarith
    calc xe ≤ (N1 L.sc : ℝ) ^ 2 * (l + xe) := h3
      _ ≤ (K.La * xd) * ((N1 L.sc : ℝ) ^ 2 * (l + xe)) := le_mul_of_one_le_left (by positivity) h1
      _ = K.La * (N1 L.sc : ℝ) ^ 2 * (l + xe) * xd := by ring
  · rw [Real.rpow_add hx0]
    unfold La
    rw [hloga]
    have h1 : (N1 L.sc : ℝ) ^ 2 ≤ (Ce * l) ^ 2 := pow_le_pow_left₀ (by positivity) hN 2
    have h2 : l + xe ≤ 2 * l * xe := by nlinarith
    calc K.La * (N1 L.sc : ℝ) ^ 2 * (l + xe) ≤ K.La * (Ce * l) ^ 2 * (2 * l * xe) := by gcongr
      _ = xe * (2 * K.La * Ce ^ 2 * l ^ 3) := by ring
      _ ≤ xe * xd := mul_le_mul_of_nonneg_left hA (by positivity)
  · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    have hpp : (0 : ℝ) < p := by linarith
    have hlp0 : 0 ≤ Real.log p := Real.log_nonneg hp1
    have hlp : Real.log p ≤ 38 * l := by
      have h1 : (p : ℝ) ≤ x ^ (38 : ℝ) := by
        refine le_trans hp0.le ?_
        unfold Scale.p0 Scale.A
        have h2 : (D.R.k : ℝ) ^ 2 ≤ (x ^ (6 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2
        have h3 : (x ^ (6 : ℝ)) ^ 2 * x ^ (26 : ℝ) = x ^ (38 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
          norm_num
        rw [← h3]
        exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx0.le _)
      have h4 := Real.log_le_log hpp h1
      rwa [Real.log_rpow hx0] at h4
    unfold Qp
    rw [Real.log_pow, Real.rpow_add hx0]
    calc (Gp L.sc : ℝ) * Real.log p ≤ (Ce * l * x ^ (e / 8)) * (38 * l) := by gcongr
      _ = x ^ (e / 8) * (38 * Ce * l ^ 2) := by ring
      _ ≤ x ^ (e / 8) * (38 * Ce * l ^ 3) := by gcongr
      _ ≤ x ^ (e / 8) * xd := mul_le_mul_of_nonneg_left hB hx8.le
  · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    have hpp : (0 : ℝ) < p := by linarith
    have hlp0 : 0 ≤ Real.log p := Real.log_nonneg hp1
    have hlp : Real.log p ≤ x ^ (e / 3) := by
      have h4 := Real.log_le_log hpp hpX.le
      unfold Scale.X' at h4
      rwa [Real.log_exp] at h4
    have hx3' : 0 < x ^ (e / 3) := Real.rpow_pos_of_pos hx0 _
    have hsplit : x ^ (11 * e / 24 + δ) = x ^ (e / 8) * x ^ (e / 3) * xd := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
      congr 1
      ring
    unfold Qp
    rw [Real.log_pow, hsplit]
    have h5 : Ce * l ≤ xd := by
      have : Ce * l ≤ 38 * Ce * l ^ 3 := by nlinarith
      linarith
    calc (Gp L.sc : ℝ) * Real.log p ≤ (Ce * l * x ^ (e / 8)) * x ^ (e / 3) := by gcongr
      _ = x ^ (e / 8) * x ^ (e / 3) * (Ce * l) := by ring
      _ ≤ x ^ (e / 8) * x ^ (e / 3) * xd := mul_le_mul_of_nonneg_left h5 (by positivity)
end Formalism.MainNotions.G
