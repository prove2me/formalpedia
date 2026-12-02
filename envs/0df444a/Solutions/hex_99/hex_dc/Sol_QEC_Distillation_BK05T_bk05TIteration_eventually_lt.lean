-- Prove2me | solution 1 for QEC.Distillation.BK05T.bk05TIteration_eventually_lt
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:18:40.632741+00:00
-- url     : https://prove2.me/submissions/c7f9822a-4e98-42f1-931a-eab207b42f61

import Definitions.hex_4e.hex_e4.Def_QEC_Distillation_FiveQubitT_Recurrence
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

set_option autoImplicit false
noncomputable section
/-
Adapted from QudeLeap/Lean-QECert, Apache-2.0 licensed,
commit 4a64933303628b4f94c4567347e86636853f64a4,
QEC/Distillation/FiveQubitT/Recurrence.lean.
Modifications: private helper names, minimal dependencies, and direct strict-decrease
argument at the limit in place of the full fixed-point classification.
-/
open scoped Topology
namespace QEC.Distillation.BK05T
private theorem rt_sqrt_three_sevenths_sq :
    Real.sqrt (3 / 7 : Real) ^ 2 = 3 / 7 := by
  exact Real.sq_sqrt (by norm_num)

private theorem rt_bk05TThreshold_pos : 0 < bk05TThreshold := by
  have hsqrt_nonneg : 0 <= Real.sqrt (3 / 7 : Real) := Real.sqrt_nonneg _
  have hsqrt_lt_one : Real.sqrt (3 / 7 : Real) < 1 := by
    nlinarith [rt_sqrt_three_sevenths_sq]
  unfold bk05TThreshold
  linarith

private theorem rt_bk05TThreshold_lt_half : bk05TThreshold < 1 / 2 := by
  have hsqrt_pos : 0 < Real.sqrt (3 / 7 : Real) :=
    Real.sqrt_pos.2 (by norm_num)
  unfold bk05TThreshold
  linarith

private theorem rt_bk05TThreshold_le_half : bk05TThreshold <= 1 / 2 :=
  rt_bk05TThreshold_lt_half.le

private theorem rt_bk05TThresholdPolynomial_threshold :
    bk05TThresholdPolynomial bk05TThreshold = 0 := by
  unfold bk05TThresholdPolynomial bk05TThreshold
  nlinarith [rt_sqrt_three_sevenths_sq]

private theorem rt_bk05TThresholdPolynomial_pos_of_lt
    (epsilon : Real) (hepsilon : epsilon < bk05TThreshold) :
    0 < bk05TThresholdPolynomial epsilon := by
  have hfactor :
      bk05TThresholdPolynomial epsilon =
        (epsilon - bk05TThreshold) *
          (7 * epsilon + 7 * bk05TThreshold - 7) := by
    calc
      bk05TThresholdPolynomial epsilon =
          bk05TThresholdPolynomial epsilon -
            bk05TThresholdPolynomial bk05TThreshold := by
              rw [rt_bk05TThresholdPolynomial_threshold]
              ring
      _ = (epsilon - bk05TThreshold) *
          (7 * epsilon + 7 * bk05TThreshold - 7) := by
            unfold bk05TThresholdPolynomial
            ring
  rw [hfactor]
  exact mul_pos_of_neg_of_neg (sub_neg.mpr hepsilon) (by
    have := rt_bk05TThreshold_lt_half
    nlinarith)

private theorem rt_bk05TRecurrence_sub_input
    (epsilon : Real) (hzero : 0 <= epsilon) (hhalf : epsilon <= 1 / 2) :
    bk05TRecurrence epsilon - epsilon =
      -(epsilon * (1 - epsilon) * (1 - 2 * epsilon) *
          bk05TThresholdPolynomial epsilon) /
        (6 * fiveQubitSuccessProbability epsilon) := by
  have hsuccess := bk05T_successProbability_pos epsilon hzero hhalf
  unfold bk05TRecurrence
  field_simp [hsuccess.ne']
  unfold bk05TThresholdPolynomial fiveQubitSuccessProbability
    fiveQubitRawTZeroCoefficient fiveQubitRawTOneCoefficient
  ring

private theorem rt_bk05TRecurrence_lt_input
    (epsilon : Real) (hzero : 0 < epsilon)
    (hthreshold : epsilon < bk05TThreshold) :
    bk05TRecurrence epsilon < epsilon := by
  have hhalf : epsilon <= 1 / 2 :=
    (hthreshold.trans rt_bk05TThreshold_lt_half).le
  have hsuccess := bk05T_successProbability_pos epsilon hzero.le hhalf
  have hcomplement : 0 < 1 - epsilon := by linarith
  have hlinear : 0 < 1 - 2 * epsilon := by
    linarith [hthreshold.trans rt_bk05TThreshold_lt_half]
  have hpolynomial :=
    rt_bk05TThresholdPolynomial_pos_of_lt epsilon hthreshold
  have hdiff : bk05TRecurrence epsilon - epsilon < 0 := by
    rw [rt_bk05TRecurrence_sub_input epsilon hzero.le hhalf]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  linarith

private theorem rt_bk05TRecurrence_zero : bk05TRecurrence 0 = 0 := by
  norm_num [bk05TRecurrence, fiveQubitSuccessProbability,
    fiveQubitRawTZeroCoefficient, fiveQubitRawTOneCoefficient]

@[simp]
private theorem rt_bk05TIteration_zero (epsilon : Real) :
    bk05TIteration epsilon 0 = epsilon := rfl

private theorem rt_bk05TIteration_succ (epsilon : Real) (rounds : Nat) :
    bk05TIteration epsilon (rounds + 1) =
      bk05TRecurrence (bk05TIteration epsilon rounds) := by
  rw [bk05TIteration, bk05TIteration, Function.iterate_succ_apply']

private theorem rt_bk05TIteration_nonneg_and_lt_threshold
    (epsilon : Real) (hzero : 0 <= epsilon)
    (hthreshold : epsilon < bk05TThreshold) (rounds : Nat) :
    0 <= bk05TIteration epsilon rounds ∧
      bk05TIteration epsilon rounds < bk05TThreshold := by
  induction rounds with
  | zero => exact ⟨hzero, hthreshold⟩
  | succ rounds ih =>
      rw [rt_bk05TIteration_succ]
      have hhalf : bk05TIteration epsilon rounds <= 1 / 2 :=
        (ih.2.trans rt_bk05TThreshold_lt_half).le
      refine ⟨bk05TRecurrence_nonneg _ ih.1 hhalf, ?_⟩
      by_cases hcurrent : bk05TIteration epsilon rounds = 0
      · rw [hcurrent, rt_bk05TRecurrence_zero]
        exact rt_bk05TThreshold_pos
      · have hcurrent_pos : 0 < bk05TIteration epsilon rounds :=
          lt_of_le_of_ne ih.1 (Ne.symm hcurrent)
        exact (rt_bk05TRecurrence_lt_input _ hcurrent_pos ih.2).trans ih.2

private theorem rt_bk05TIteration_antitone
    (epsilon : Real) (hzero : 0 <= epsilon)
    (hthreshold : epsilon < bk05TThreshold) :
    Antitone (bk05TIteration epsilon) := by
  apply antitone_nat_of_succ_le
  intro rounds
  rw [rt_bk05TIteration_succ]
  have hinvariant :=
    rt_bk05TIteration_nonneg_and_lt_threshold epsilon hzero hthreshold rounds
  by_cases hcurrent : bk05TIteration epsilon rounds = 0
  · rw [hcurrent, rt_bk05TRecurrence_zero]
  · exact (rt_bk05TRecurrence_lt_input _
      (lt_of_le_of_ne hinvariant.1 (Ne.symm hcurrent)) hinvariant.2).le

private theorem rt_bk05TRecurrence_continuousAt
    (epsilon : Real) (hzero : 0 <= epsilon) (hhalf : epsilon <= 1 / 2) :
    ContinuousAt bk05TRecurrence epsilon := by
  have hsuccess := bk05T_successProbability_pos epsilon hzero hhalf
  have hrawZero : ContinuousAt fiveQubitRawTZeroCoefficient epsilon := by
    unfold fiveQubitRawTZeroCoefficient
    fun_prop
  have hrawOne : ContinuousAt fiveQubitRawTOneCoefficient epsilon := by
    unfold fiveQubitRawTOneCoefficient
    fun_prop
  have hsuccessContinuous :
      ContinuousAt fiveQubitSuccessProbability epsilon := by
    unfold fiveQubitSuccessProbability
    exact hrawZero.add hrawOne
  unfold bk05TRecurrence
  exact hrawZero.div hsuccessContinuous hsuccess.ne'

/-- Below the exact threshold, recursive accepted errors converge to zero. -/
private theorem rt_bk05TIteration_tendsto_zero
    (epsilon : Real) (hzero : 0 <= epsilon)
    (hthreshold : epsilon < bk05TThreshold) :
    Filter.Tendsto (bk05TIteration epsilon) Filter.atTop (nhds 0) := by
  let sequence : Nat -> Real := bk05TIteration epsilon
  have hinvariant : ∀ rounds,
      0 <= sequence rounds ∧ sequence rounds < bk05TThreshold := by
    intro rounds
    exact rt_bk05TIteration_nonneg_and_lt_threshold
      epsilon hzero hthreshold rounds
  have hanti : Antitone sequence :=
    rt_bk05TIteration_antitone epsilon hzero hthreshold
  have hbdd : BddBelow (Set.range sequence) := by
    refine ⟨0, ?_⟩
    rintro value ⟨rounds, rfl⟩
    exact (hinvariant rounds).1
  let limit : Real := ⨅ rounds, sequence rounds
  have htendsto : Filter.Tendsto sequence Filter.atTop (nhds limit) := by
    exact tendsto_atTop_ciInf hanti hbdd
  have hlimit_nonneg : 0 <= limit := by
    exact le_ciInf fun rounds => (hinvariant rounds).1
  have hlimit_le_input : limit <= epsilon := by
    have hle : limit <= sequence 0 := ciInf_le hbdd 0
    simpa [limit, sequence] using hle
  have hlimit_half : limit <= 1 / 2 := by
    linarith [hlimit_le_input, hthreshold, rt_bk05TThreshold_lt_half]
  have hcontinuous : ContinuousAt bk05TRecurrence limit :=
    rt_bk05TRecurrence_continuousAt limit hlimit_nonneg hlimit_half
  have hmap : Filter.Tendsto
      (fun rounds => bk05TRecurrence (sequence rounds)) Filter.atTop
      (nhds (bk05TRecurrence limit)) :=
    hcontinuous.tendsto.comp htendsto
  have hsucc_atTop : Filter.Tendsto (fun rounds : Nat => rounds + 1)
      Filter.atTop Filter.atTop := by
    exact (strictMono_nat_of_lt_succ fun rounds =>
      Nat.lt_succ_self (rounds + 1)).tendsto_atTop
  have hshift : Filter.Tendsto (fun rounds => sequence (rounds + 1))
      Filter.atTop (nhds limit) := htendsto.comp hsucc_atTop
  have hmap_shift : Filter.Tendsto (fun rounds => sequence (rounds + 1))
      Filter.atTop (nhds (bk05TRecurrence limit)) := by
    simpa [sequence, rt_bk05TIteration_succ] using hmap
  have hfixed : bk05TRecurrence limit = limit :=
    tendsto_nhds_unique hmap_shift hshift
  have hlimit_zero : limit = 0 := by
    by_contra hne
    have hpos : 0 < limit := lt_of_le_of_ne hlimit_nonneg (Ne.symm hne)
    have hlt : limit < bk05TThreshold := hlimit_le_input.trans_lt hthreshold
    have hstrict := rt_bk05TRecurrence_lt_input limit hpos hlt
    rw [hfixed] at hstrict
    exact (lt_irrefl limit) hstrict
  simpa [sequence, hlimit_zero] using htendsto


end QEC.Distillation.BK05T
open QEC.Distillation.BK05T

theorem solution (epsilon target : Real) (hzero : 0 <= epsilon)
    (hthreshold : epsilon < bk05TThreshold) (htarget : 0 < target) :
    ∃ rounds : Nat, bk05TIteration epsilon rounds < target := by
  have htendsto := rt_bk05TIteration_tendsto_zero epsilon hzero hthreshold
  exact ((tendsto_order.mp htendsto).2 target htarget).exists
