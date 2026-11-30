-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.size_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:32:12.942128+00:00
-- url     : https://prove2.me/submissions/9260a6c2-70c7-4073-ab0b-a40b91fc6d3e

import Definitions.hex_a4.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefSide
import Definitions.hex_ae.hex_67.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_GridSquaresIndexEstimate
import Definitions.hex_70.hex_67.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocGlobIncl
import Definitions.hex_e9.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGlobalInclusion_SmulMemIdealSmul
import Definitions.hex_77.hex_1c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SlopeIneqMean
import Definitions.hex_d1.hex_fb.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_TwistFinrankEq
import Definitions.hex_e5.hex_cf.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PDescentCutA
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Theorems.hex_ae.hex_4d.Thm_Formalism_L2_Indef_Tree_size_arith
import Theorems.hex_47.hex_74.Thm_Formalism_L2_Indef_Tree_Sig0_nonneg
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open Module NumberField IsDedekindDomain Finset
open Formalism.DivisionValues (vw lw meanLog matLat)
open Formalism.PairingDivisionLocalBalance (Pl wt HtLe meanInf)
open Formalism.HN (muMaxDef htMap)
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {Df : DefSide Bs}
set_option maxHeartbeats 1000000
namespace Formalism.L2.Indef.Tree
theorem _root_.solution (O : FunData K Df) (C x CH b : ℝ) (hC : 1 ≤ C) (hx : 1 ≤ x)
    (hL1 : 1 ≤ Real.log b) (hLx : Real.log b + Real.log x ≤ 3 * Real.log b)
    (hH1 : leafHypothesesConst O) (hB5 : DegreeAndSizeBounds O C b) (hB7 : PrimePowerModuliSumBound O C b) (hCS : LeafCS O b) (hWt : LeafWt O C b)
    (hPol : LeafPol O C x CH b) :
    O.EMM C + O.bIP C b + 2 * (Formalism.AtG.gridBudgetIdx O.m O.N (max (O.bArch C b + 6 * O.bDel C b) (O.bTH C x b))
      (O.bTH C x b) (O.bDel C b) O.S0 (O.ee C b) O.qq + O.bFP C b / 2) ≤ x ^ CH * b := by
  obtain ⟨hm2, hmk, hmf4, hfk⟩ := hH1
  obtain ⟨hB5a, hB5b, hB5c, hB5d, hB5e⟩ := hB5
  obtain ⟨_, hB7b⟩ := hB7
  obtain ⟨hWt1, hWt2, hWt3⟩ := hWt
  have hP : O.pol C b ≤ x ^ CH := hPol
  have hCS' : O.cS ≤ 45 * O.f * Real.log b := hCS
  have hm4 : 1 ≤ O.m ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hf1n : 1 ≤ O.f := le_trans hm4 hmf4
  have hm : (1 : ℝ) ≤ O.m := by exact_mod_cast (by omega : 1 ≤ O.m)
  have hm2r : (2 : ℝ) ≤ O.m := by exact_mod_cast hm2
  have hk : (O.m : ℝ) + 3 ≤ O.k := by exact_mod_cast hmk
  have hf : (1 : ℝ) ≤ O.f := by exact_mod_cast hf1n
  have hfk' : (O.f : ℝ) ≤ O.k := by exact_mod_cast hfk
  have hN : (O.N : ℝ) = O.k + O.m * (O.tt + (O.k + O.m + 5) + 1) := by
    simp only [FunData.N, FunData.s]
    push_cast
    ring
  have hrN : (O.k : ℝ) + O.m - 1 ≤ O.N := by
    rw [hN]
    have h0 : (0 : ℝ) ≤ O.m * (O.tt + (O.k + O.m + 5)) := by positivity
    nlinarith
  have hN1 : (1 : ℝ) ≤ O.N := by linarith
  have hmf : (2 : ℝ) ≤ O.m * O.f := by nlinarith
  have hNN : (O.N : ℝ) ≤ (O.N : ℝ) ^ 2 := by nlinarith
  have hb2N : 2 * (O.N : ℝ) ≤ b := by
    have h1 := mul_le_mul_of_nonneg_right hmf (sq_nonneg (O.N : ℝ))
    linarith
  have hbfN : (O.f : ℝ) * (2 * (O.N : ℝ)) ≤ b := by
    have h2 : (0 : ℝ) ≤ (O.f : ℝ) * O.N * (O.m * O.N - 2) := by
      apply mul_nonneg (by positivity)
      nlinarith
    nlinarith
  have hb : 1 ≤ b := by linarith
  have hSg0 := Sig0_nonneg O C b
  have hcs0 : 0 ≤ O.cS := by
    unfold FunData.cS
    exact Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hlx : Real.log x ≤ 2 * Real.log b := by linarith
  have hnp1 : 1 ≤ O.np := by
    unfold FunData.np FunData.r
    have h0 : (0 : ℝ) ≤ O.m * (O.k + O.m + 4) := by positivity
    nlinarith
  have hRp1 : 1 ≤ O.Rp C := by
    unfold FunData.Rp
    have h1 : (0 : ℝ) ≤ ((O.m : ℝ) + 1) * ((O.ga C : ℝ) + 1) := by positivity
    have h2 : (0 : ℝ) ≤ (O.Lc : ℝ) := Nat.cast_nonneg _
    linarith
  have hlg0 : 0 ≤ Real.log (O.np * O.Rp C) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hnp1 hRp1)
  have hfN0 : (0 : ℝ) < (O.f : ℝ) * (2 * (O.N : ℝ)) := mul_pos (by linarith) (by linarith)
  have hBw0 : (0 : ℝ) < O.Bw := by linarith
  have hlfN : Real.log ((O.f : ℝ) * (2 * (O.N : ℝ))) ≤ Real.log b := Real.log_le_log hfN0 hbfN
  have hl2N : Real.log (2 * (O.N : ℝ)) ≤ Real.log b := Real.log_le_log (by linarith) hb2N
  have hl1 : Real.log ((O.f : ℝ) * (2 * (O.N : ℝ))) ≤ 1 + Real.log b := by linarith
  have hl2 : Real.log (O.Bw * (2 * (O.N : ℝ))) ≤ C * Real.log b + 1 + Real.log b := by
    rw [Real.log_mul hBw0.ne' (by linarith)]
    linarith
  have hl3 : Real.log ((O.f : ℝ) * (2 * (O.N : ℝ)) * O.Bw) ≤ 1 + Real.log b + C * Real.log b := by
    rw [Real.log_mul hfN0.ne' hBw0.ne']
    linarith
  have key := size_arith (O.f : ℝ) O.k O.m O.N (Real.log b) (O.PPF C b) O.Bw C b (Real.log x) (O.Sig0 C b)
    O.cS O.np (O.Rp C) (Real.log (O.np * O.Rp C)) (Real.log ((O.f : ℝ) * (2 * (O.N : ℝ))))
    (Real.log (O.Bw * (2 * (O.N : ℝ)))) (Real.log ((O.f : ℝ) * (2 * (O.N : ℝ)) * O.Bw)) (O.EMM C) (O.bIP C b)
    (O.bFP C b) (O.bArch C b) (O.bDel C b) (O.bTH C x b) hm hf hfk' hrN hb hL1 hC hSg0 hB7b hcs0 hCS' hlx
    (by linarith) hB5c (by linarith) hB5d hlg0 hB5e hl1 hl2 hl3 (by linarith) hWt2 rfl rfl rfl rfl rfl rfl
  exact le_trans key (mul_le_mul_of_nonneg_right hP (by linarith))
end Formalism.L2.Indef.Tree
