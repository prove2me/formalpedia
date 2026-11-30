-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.rank_contribution_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:47:11.866075+00:00
-- url     : https://prove2.me/submissions/88c73968-cb1b-463d-81af-0a614c82464b

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Theorems.hex_11.hex_2b.Thm_Formalism_MainNotions_KappaEndpoints_log_scale_eq_L
import Theorems.hex_94.hex_0a.Thm_Formalism_MainNotions_KappaEndpoints_one_lt_scale_L
import Theorems.hex_8f.hex_f2.Thm_Formalism_MainNotions_KappaEndpoints_two_le_scale_b
import Theorems.hex_95.hex_fd.Thm_Formalism_MainNotions_KappaEndpoints_two_rank_add_two_eq_m
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (large₂ : SizeData₂ D) (X : TermTie D)
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution {C Ch Cc : ℝ} (hC : 0 ≤ C) (j : ℕ) (hj : j ∈ Finset.Icc 1 D.R.rS) :
    k2A1 large₂ C Ch Cc j ≤ k2A D large₂ (k2Cf C Ch Cc) j := by
  have hjr : j ≤ D.R.rS := (Finset.mem_Icc.1 hj).2
  have hm := two_rank_add_two_eq_m D
  have hmk := D.R.m_add_three_le_k
  have hjk : j ≤ D.R.k - 1 := by omega
  have hk1 : 1 ≤ D.R.k := by omega
  have hb0 : 0 < large₂.sc.b := by linarith [two_le_scale_b D large₂]
  have hcast : ((j * (D.R.k - 1 - j) * D.R.f : ℕ) : ℝ) = (j : ℝ) * ((D.R.k : ℝ) - 1 - j) * D.R.f := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hjk, Nat.cast_sub hk1, Nat.cast_one]
  have hk0 : (0 : ℝ) < D.R.k := by exact_mod_cast hk1
  have hCf : C ≤ k2Cf C Ch Cc := by unfold k2Cf; nlinarith [sq_nonneg C, sq_nonneg Ch, sq_nonneg Cc]
  have hQ : (C / (D.R.k : ℝ)) ^ ((j : ℝ) * ((D.R.k : ℝ) - 1 - j) * D.R.f) ≤
      (k2Cf C Ch Cc / D.R.k) ^ (j * (D.R.k - 1 - j) * D.R.f) := by
    rw [← hcast, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hCf hk0.le) _
  have hHb : ∀ c y : ℝ, Hb large₂.sc.b c D.R.m D.R.f ^ y = Real.exp (large₂.sc.L * (c * (D.R.m : ℝ) ^ 2 * D.R.f * y)) := by
    intro c y
    unfold Hb
    rw [← Real.rpow_mul hb0.le, Real.rpow_def_of_pos hb0, log_scale_eq_L D large₂]
  have hL : 0 < large₂.sc.L := lt_trans one_pos (one_lt_scale_L D large₂)
  have hmR : (2 : ℝ) ≤ D.R.m := by exact_mod_cast D.R.two_le_m
  have hrm : (D.R.rS : ℝ) ≤ D.R.m := by exact_mod_cast (by omega : D.R.rS ≤ D.R.m)
  have hr0 : (0 : ℝ) ≤ D.R.rS := Nat.cast_nonneg _
  have hr4 : (D.R.rS : ℝ) ^ 4 ≤ (D.R.m : ℝ) ^ 4 := pow_le_pow_left₀ hr0 hrm 4
  have hm4 : (D.R.m : ℝ) ≤ (D.R.m : ℝ) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
  have hj2 : ((j : ℝ) + 1) / 2 ≤ (D.R.m : ℝ) ^ 4 := by
    have : (j : ℝ) ≤ D.R.rS := by exact_mod_cast hjr
    linarith
  have hf0 : (0 : ℝ) ≤ D.R.f := Nat.cast_nonneg _
  have hexp : Hb large₂.sc.b C D.R.m D.R.f ^ (C * (D.R.rS : ℝ) ^ 4) * Hb large₂.sc.b Ch D.R.m D.R.f ^ (Ch * (D.R.rS : ℝ) ^ 4) *
      Hb large₂.sc.b C D.R.m D.R.f ^ (((j : ℝ) + 1) / 2) * Hb large₂.sc.b Cc D.R.m D.R.f ^ (Cc * (D.R.rS : ℝ)) ≤
      Real.exp (k2Cf C Ch Cc * (D.R.m : ℝ) ^ 6 * D.R.f * large₂.sc.L) := by
    rw [hHb, hHb, hHb, hHb, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have key : C * (C * (D.R.rS : ℝ) ^ 4) + Ch * (Ch * (D.R.rS : ℝ) ^ 4) + C * (((j : ℝ) + 1) / 2) + Cc * (Cc * (D.R.rS : ℝ)) ≤
        k2Cf C Ch Cc * (D.R.m : ℝ) ^ 4 := by
      unfold k2Cf
      have t1 : C * (C * (D.R.rS : ℝ) ^ 4) ≤ C ^ 2 * (D.R.m : ℝ) ^ 4 := by
        have := mul_le_mul_of_nonneg_left hr4 (sq_nonneg C); nlinarith
      have t2 : Ch * (Ch * (D.R.rS : ℝ) ^ 4) ≤ Ch ^ 2 * (D.R.m : ℝ) ^ 4 := by
        have := mul_le_mul_of_nonneg_left hr4 (sq_nonneg Ch); nlinarith
      have t3 : C * (((j : ℝ) + 1) / 2) ≤ C * (D.R.m : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hj2 hC
      have t4 : Cc * (Cc * (D.R.rS : ℝ)) ≤ Cc ^ 2 * (D.R.m : ℝ) ^ 4 := by
        have := mul_le_mul_of_nonneg_left (le_trans hrm hm4) (sq_nonneg Cc); nlinarith
      have t5 : 0 ≤ (D.R.m : ℝ) ^ 4 := by positivity
      nlinarith
    have hfac : 0 ≤ large₂.sc.L * ((D.R.m : ℝ) ^ 2 * D.R.f) := by positivity
    have := mul_le_mul_of_nonneg_left key hfac
    calc _ = large₂.sc.L * ((D.R.m : ℝ) ^ 2 * D.R.f) * (C * (C * (D.R.rS : ℝ) ^ 4) + Ch * (Ch * (D.R.rS : ℝ) ^ 4) +
          C * (((j : ℝ) + 1) / 2) + Cc * (Cc * (D.R.rS : ℝ))) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  unfold k2A1 k2A
  have hQ0 : 0 ≤ (C / (D.R.k : ℝ)) ^ ((j : ℝ) * ((D.R.k : ℝ) - 1 - j) * D.R.f) := Real.rpow_nonneg (by positivity) _
  calc _ = (C / (D.R.k : ℝ)) ^ ((j : ℝ) * ((D.R.k : ℝ) - 1 - j) * D.R.f) *
        (Hb large₂.sc.b C D.R.m D.R.f ^ (C * (D.R.rS : ℝ) ^ 4) * Hb large₂.sc.b Ch D.R.m D.R.f ^ (Ch * (D.R.rS : ℝ) ^ 4) *
      Hb large₂.sc.b C D.R.m D.R.f ^ (((j : ℝ) + 1) / 2) * Hb large₂.sc.b Cc D.R.m D.R.f ^ (Cc * (D.R.rS : ℝ))) := by ring
    _ ≤ (k2Cf C Ch Cc / D.R.k) ^ (j * (D.R.k - 1 - j) * D.R.f) * Real.exp (k2Cf C Ch Cc * (D.R.m : ℝ) ^ 6 * D.R.f * large₂.sc.L) :=
        mul_le_mul hQ hexp (by rw [hHb, hHb, hHb, hHb]; positivity) (by
          have : 0 ≤ k2Cf C Ch Cc / (D.R.k : ℝ) := div_nonneg (le_trans hC hCf) hk0.le
          positivity)
    _ = _ := by ring
end Formalism.MainNotions.KappaEndpoints
