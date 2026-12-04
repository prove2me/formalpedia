-- Prove2me | solution 1 for GlobalTheory.ArchNorm.sizes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:05:14.771395+00:00
-- url     : https://prove2.me/submissions/06524658-2b02-4df8-9251-f9fc888da1ac

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_1e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryDoubleCosetClassesFiniteCardLe
import Definitions.hex_90.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeanInfPosLogLe
import Definitions.hex_d0.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumCoeffMonomial
import Definitions.hex_35.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryRationalConjIntersectionCardDvdInvariant
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_18.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPairCoordinatesConjugateBoundStatement
import Definitions.hex_de.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBoundMeansPosLogAreaNormalisedThetaStatement
import Definitions.hex_eb.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicDataStatement
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationDenominatorsAndHostFieldSizesStatement
import Definitions.hex_b2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeUnitNormSqNonneg
import Theorems.hex_6f.hex_a7.Thm_GlobalTheory_ArchNorm_le_exp_posLog
import Theorems.hex_12.hex_70.Thm_GlobalTheory_ArchNorm_pow_le_exp
import Theorems.hex_cb.hex_20.Thm_GlobalTheory_ArchNorm_mul_le_exp
import Theorems.hex_58.hex_e9.Thm_GlobalTheory_ArchNorm_le_exp_self
import Theorems.hex_e5.hex_51.Thm_GlobalTheory_ArchNorm_cls_le_exp
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_95.hex_0f.Thm_GlobalTheory_IsAnalyticGroupChart_exp_log
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ArchNorm
set_option maxHeartbeats 1600000
namespace GlobalTheory.ArchNorm
theorem _root_.solution (f N a d s Q ch cT ca cd : ℕ) (B L r ν A : ℝ) (hf : 1 ≤ f) (hN : 1 ≤ N) (had : a ≤ d)
    (hd : d ≤ 2 * N) (hs : (s : ℝ) ≤ 2 * f * B) (hQ : 0 < Q) (hB : 1 ≤ B) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hrL : Real.log r ≤ L) (hν : 0 ≤ ν) (hA : 0 ≤ A) (hch : ch ≤ cd * Q ^ (d ^ 2 + 4))
    (hcT : cT ≤ 2 ^ (d * s))
    (hcd : (cd : ℝ) ≤ (12 * (f : ℝ) ^ 2 * (d : ℝ) ^ 4 * r ^ 2) ^ (6 * f * d ^ 2))
    (hca : (ca : ℝ) ≤ (12 * (f : ℝ) ^ 2 * (a : ℝ) ^ 4 * r ^ 2) ^ (6 * f * a ^ 2)) :
    (ch : ℝ) * cT * ((ca : ℝ) ^ 2 * (Q : ℝ) ^ (a * d) * (((a.factorial : ℝ) ^ s) ^ 2 *
      (3 * (2 * ((f * a * d : ℕ) : ℝ) * r + 1) ^ (f * a * d) * ν ^ (f * a * d) *
        (2 * Real.exp 1 * Real.pi * B / A) ^ (a * s)))) ≤
    Real.exp (1100 * f * (2 * (N : ℝ)) * B * (L + Real.log (B * (2 * (N : ℝ)))) +
      1100 * f * (N : ℝ) ^ 2 * (L + Real.log ((f : ℝ) * (2 * (N : ℝ)) * B)) + 1100 * (N : ℝ) ^ 2 * Real.log Q +
      (4 * f * (N : ℝ) ^ 2 * Real.posLog ν + 4 * f * N * B * Real.posLog A⁻¹)) := by
  have hf' : (1 : ℝ) ≤ f := by exact_mod_cast hf
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (d : ℝ) ≤ 2 * N := by exact_mod_cast hd
  have ha' : (a : ℝ) ≤ 2 * N := by exact_mod_cast had.trans hd
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  generalize (N : ℝ) = n at *
  have hm1 : B * (2 * n) = Real.exp (Real.log (B * (2 * n))) := (Real.exp_log (by positivity)).symm
  have hm0 : 0 ≤ Real.log (B * (2 * n)) := Real.log_nonneg (by nlinarith)
  have hfn : 1 ≤ (f : ℝ) * (2 * n) := by nlinarith
  have hl1 : (f : ℝ) * (2 * n) * B = Real.exp (Real.log ((f : ℝ) * (2 * n) * B)) :=
    (Real.exp_log (by positivity)).symm
  have hl0 : 0 ≤ Real.log ((f : ℝ) * (2 * n) * B) := Real.log_nonneg (by nlinarith)
  have hq1 : (Q : ℝ) ≤ Real.exp (Real.log Q) := (Real.exp_log (by positivity)).ge
  have hq0 : 0 ≤ Real.log Q := Real.log_nonneg hQ'
  have hr1 : r ≤ Real.exp L := (Real.exp_log (by positivity)).ge.trans (Real.exp_le_exp.2 hrL)
  have hv1 := le_exp_posLog ν
  have hv0 : 0 ≤ Real.posLog ν := Real.posLog_nonneg
  have hu1 := le_exp_posLog A⁻¹
  have hu0 : 0 ≤ Real.posLog A⁻¹ := Real.posLog_nonneg
  generalize Real.log (B * (2 * n)) = m at *
  generalize Real.log ((f : ℝ) * (2 * n) * B) = l at *
  generalize Real.log Q = q at *
  generalize Real.posLog ν = v at *
  generalize Real.posLog A⁻¹ = u at *
  have hfl : (f : ℝ) * (2 * n) ≤ Real.exp l := by nlinarith
  have had' : (a : ℝ) * d ≤ 4 * n ^ 2 := by nlinarith
  have hG : ((f * a * d : ℕ) : ℝ) ≤ 4 * f * n ^ 2 := by push_cast; nlinarith
  have hG0 : (0 : ℝ) ≤ ((f * a * d : ℕ) : ℝ) := Nat.cast_nonneg _
  have e1 := hcd.trans (cls_le_exp f d n r l L hf hd' (by linarith) hl0 (by linarith) hfl hr1)
  have e2 := hca.trans (cls_le_exp f a n r l L hf ha' (by linarith) hl0 (by linarith) hfl hr1)
  have e3 : (ch : ℝ) ≤ Real.exp (24 * f * n ^ 2 * (12 + 4 * l + 2 * L) + 8 * n ^ 2 * q) := by
    have : (ch : ℝ) ≤ cd * (Q : ℝ) ^ (d ^ 2 + 4) := by exact_mod_cast hch
    refine this.trans (mul_le_exp (by positivity) e1 (pow_le_exp (by positivity) hq0 hq1 ?_))
    push_cast; nlinarith
  have e4 : (cT : ℝ) ≤ Real.exp (4 * f * n * B * 2) := by
    have : (cT : ℝ) ≤ (2 : ℝ) ^ (d * s) := by exact_mod_cast hcT
    refine this.trans (pow_le_exp (by positivity) (by positivity) (le_exp_self 2) ?_)
    push_cast
    have := mul_le_mul hd' hs hs0 (by positivity)
    linarith
  have e5 : (ca : ℝ) ^ 2 ≤ Real.exp (2 * (24 * f * n ^ 2 * (12 + 4 * l + 2 * L))) :=
    pow_le_exp (by positivity) (by positivity) e2 (by norm_num)
  have e6 : (Q : ℝ) ^ (a * d) ≤ Real.exp (4 * n ^ 2 * q) :=
    pow_le_exp (by positivity) hq0 hq1 (by push_cast; exact had')
  have e7 : ((a.factorial : ℝ) ^ s) ^ 2 ≤ Real.exp (2 * (2 * f * B * (2 * n * m))) := by
    refine pow_le_exp (by positivity) (by positivity) (pow_le_exp (by positivity) (by positivity) ?_ hs)
      (by norm_num)
    have : (a.factorial : ℝ) ≤ (a : ℝ) ^ a := by exact_mod_cast Nat.factorial_le_pow a
    exact this.trans (pow_le_exp ha0 hm0 (by nlinarith) ha')
  have e8 : (2 * ((f * a * d : ℕ) : ℝ) * r + 1) ^ (f * a * d) ≤
      Real.exp (4 * f * n ^ 2 * (3 + (2 * l + L))) := by
    refine pow_le_exp (by positivity) (by positivity) ?_ hG
    have h1 : ((f : ℝ) * (2 * n)) ^ 2 ≤ Real.exp (2 * l) := pow_le_exp (by positivity) hl0 hfl (by norm_num)
    have h2 : ((f * a * d : ℕ) : ℝ) ≤ Real.exp (2 * l) := by
      refine hG.trans (le_trans ?_ h1)
      have : 0 ≤ f * n ^ 2 * (f - 1) := by have : 0 ≤ (f : ℝ) - 1 := by linarith
                                           positivity
      nlinarith
    have h3 := mul_le_exp (by linarith) h2 hr1
    have h4 : 1 ≤ Real.exp (2 * l + L) := Real.one_le_exp (by linarith)
    have h5 := mul_le_exp (Real.exp_pos _).le (le_exp_self 3) (le_refl (Real.exp (2 * l + L)))
    linarith
  have e9 : ν ^ (f * a * d) ≤ Real.exp (4 * f * n ^ 2 * v) := pow_le_exp hν hv0 hv1 hG
  have e10 : (2 * Real.exp 1 * Real.pi * B / A) ^ (a * s) ≤ Real.exp (4 * f * n * B * (2 + 1 + 4 + m + u)) := by
    refine pow_le_exp (by positivity) (by positivity) ?_ ?_
    · rw [div_eq_mul_inv]
      refine mul_le_exp (by positivity) (mul_le_exp (by positivity) (mul_le_exp (by positivity)
        (mul_le_exp (by positivity) (le_exp_self 2) le_rfl) (Real.pi_le_four.trans (le_exp_self 4))) ?_) hu1
      nlinarith
    · push_cast
      have := mul_le_mul ha' hs hs0 (by positivity)
      linarith
  refine (mul_le_exp (by positivity) (mul_le_exp (by positivity) e3 e4)
    (mul_le_exp (by positivity) (mul_le_exp (by positivity) e5 e6)
      (mul_le_exp (by positivity) e7 (mul_le_exp (by positivity) (mul_le_exp (by positivity)
        (mul_le_exp (by positivity) (le_exp_self 3) e8) e9) e10)))).trans (Real.exp_le_exp.2 ?_)
  have hn2 : 1 ≤ n ^ 2 := by nlinarith
  have t2 : 1 ≤ (f : ℝ) * n ^ 2 := by nlinarith
  have t1 : 0 ≤ (f : ℝ) * n * B := by positivity
  have p1 := mul_nonneg t1 hm0
  have p2 := mul_le_mul_of_nonneg_left hL t1
  have p3 := mul_nonneg (zero_le_one.trans t2) hl0
  have p4 := mul_le_mul_of_nonneg_left hL (zero_le_one.trans t2)
  have p5 := mul_nonneg (zero_le_one.trans hn2) hq0
  linarith
end GlobalTheory.ArchNorm
