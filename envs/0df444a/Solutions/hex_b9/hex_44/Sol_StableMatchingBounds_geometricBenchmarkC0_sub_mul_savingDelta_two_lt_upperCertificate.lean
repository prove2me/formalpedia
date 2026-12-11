-- Prove2me | solution 1 for StableMatchingBounds.geometricBenchmarkC0_sub_mul_savingDelta_two_lt_upperCertificate
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:31:23.739617+00:00
-- url     : https://prove2.me/submissions/a78fa803-1bb9-4285-83fb-da0a8fc9e0f6

import Mathlib
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Order.UpperLower.Principal
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Notation
import Definitions.hex_af.hex_fc.Def_StableMatchingBounds_AdditiveSavings_IntegratedSavings
import Definitions.hex_22.hex_c6.Def_StableMatchingBounds_AdditiveSavings_TailDeficit
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_bd.hex_75.Def_StableMatchingBounds_ConeCandidates_SupportSize
import Definitions.hex_cc.hex_61.Def_StableMatchingBounds_ConeCandidates_UnrevealedDepth
import Definitions.hex_97.hex_f9.Def_StableMatchingBounds_Cone_Execution
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
import Definitions.hex_1e.hex_d2.Def_StableMatchingBounds_Numerics_BasicSavings
import Definitions.hex_11.hex_4d.Def_StableMatchingBounds_Numerics_GeometricBenchmark
import Definitions.hex_ff.hex_1b.Def_StableMatchingBounds_Numerics_LogApproximation
import Definitions.hex_e7.hex_a7.Def_StableMatchingBounds_Preliminaries_Boundary
import Definitions.hex_ff.hex_27.Def_StableMatchingBounds_Preliminaries_OutwardOrder
import Definitions.hex_80.hex_bc.Def_StableMatchingBounds_Reveal
import Definitions.hex_e2.hex_37.Def_StableMatchingBounds_Reveal_PriorityMeasure
import Definitions.hex_78.hex_ce.Def_StableMatching_Algorithm_GaleShapley_Correctness
import Definitions.hex_a4.hex_df.Def_StableMatching_Algorithm_GaleShapley_Invariants
import Definitions.hex_34.hex_f4.Def_StableMatching_Algorithm_GaleShapley_Iteration
import Definitions.hex_89.hex_35.Def_StableMatching_Algorithm_GaleShapley_MatchingOutput
import Definitions.hex_6b.hex_3a.Def_StableMatching_Algorithm_GaleShapley_StableOutput
import Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
import Definitions.hex_ad.hex_f3.Def_StableMatching_Algorithm_GaleShapley_Step
import Definitions.hex_9a.hex_54.Def_StableMatching_Algorithm_GaleShapley_Termination
import Definitions.hex_ca.hex_08.Def_StableMatching_Basic_DisjointMarket
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_7f.hex_d7.Def_StableMatching_Basic_LabeledRanks
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_eb.hex_d8.Def_StableMatching_Basic_Submarket
import Definitions.hex_2f.hex_e2.Def_StableMatching_Examples_Basic
import Definitions.hex_c5.hex_39.Def_StableMatching_Lattice_Distributive
import Definitions.hex_2c.hex_2e.Def_StableMatching_Lattice_Finite
import Definitions.hex_53.hex_e1.Def_StableMatching_Lattice_Lattice
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order
import Definitions.hex_f4.hex_e6.Def_StableMatching_Lattice_PartnerThreshold
import Definitions.hex_75.hex_2a.Def_StableMatching_Rotation_Birkhoff
import Definitions.hex_fe.hex_69.Def_StableMatching_Rotation_ConstructExpose
import Definitions.hex_45.hex_32.Def_StableMatching_Rotation_DefEquality
import Definitions.hex_80.hex_cd.Def_StableMatching_Rotation_Edge
import Definitions.hex_15.hex_f7.Def_StableMatching_Rotation_Elimination_MatchingElimination
import Definitions.hex_de.hex_22.Def_StableMatching_Rotation_Elimination_PartnerConstruction
import Definitions.hex_f6.hex_fa.Def_StableMatching_Rotation_Equiv
import Definitions.hex_b5.hex_fa.Def_StableMatching_Rotation_Execution
import Definitions.hex_bd.hex_61.Def_StableMatching_Rotation_Exposed
import Definitions.hex_90.hex_2e.Def_StableMatching_Rotation_Order
import Theorems.hex_03.hex_7a.Thm_StableMatchingBounds_logApprox_bounds
import Theorems.hex_0b.hex_07.Thm_StableMatchingBounds_partialSum_add_remainder_lt_savingDelta_two

open Filter Topology Asymptotics

namespace StableMatchingBounds

/-- 対数差の項は、逆数の台形評価で上から抑えられる。 -/
private theorem log_one_add_inv_lt_trapezoid (k : ℕ) :
    Real.log (1 + 1 / ((k : ℝ) + 1)) <
      (1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 2)) / 2 := by
  let j : ℚ := (k : ℚ) + 1
  have hj : 0 < j := by dsimp [j]; positivity
  let z : ℚ := 1 + 1 / j
  have hz : 1 < z := lt_add_of_pos_right 1 (one_div_pos.mpr hj)
  have hLog := (logApprox_bounds 0 z hz).2
  have hzNe : z + 1 ≠ 0 := by linarith
  have hzPos : 0 < z := zero_lt_one.trans hz
  have hDen : 1 - ((z - 1) / (z + 1)) ^ 2 = 4 * z / (z + 1) ^ 2 := by
    field_simp
    ring
  have hUpper : logApproxUpper 0 z = (z - 1 / z) / 2 := by
    simp only [logApproxUpper, logApproxLower, Finset.range_zero, Finset.sum_empty, mul_zero,
      zero_add, Nat.cast_zero, pow_one, one_mul, hDen]
    field_simp
    ring
  have hRatio : z = (j + 1) / j := by
    dsimp [z]
    field_simp
  have hInv : (z - 1 / z) / 2 = (1 / j + 1 / (j + 1)) / 2 := by
    rw [hRatio, one_div_div]
    have hj1 : 0 < j + 1 := by linarith
    field_simp
    ring
  rw [hUpper, hInv] at hLog
  dsimp only [z, j] at hLog
  push_cast at hLog
  convert hLog using 2
  ring_nf

/-- 付録Bの残差に現れる有理式は、差を足すと望遠和になる。 -/
private theorem hasSum_geometric_remainder (N : ℕ) :
    let remainder (k : ℕ) := 1 / (2 * ((k : ℝ) + 1)) + 3 / (2 * ((k : ℝ) + 2))
    HasSum (fun k => remainder (k + N) - remainder (k + 1 + N)) (remainder N) := by
  let remainder (k : ℕ) := 1 / (2 * ((k : ℝ) + 1)) + 3 / (2 * ((k : ℝ) + 2))
  have hDecreasing (k : ℕ) : remainder (k + 1) ≤ remainder k := by
    simp only [remainder, Nat.cast_add, Nat.cast_one]
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    apply add_le_add
    · exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    · exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have hTendsto : Tendsto (fun k : ℕ => remainder (k + N)) atTop (𝓝 0) := by
    have hNat : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hInv (c : ℝ) : Tendsto (fun k : ℕ => ((k : ℝ) + c)⁻¹) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_right _ c hNat).inv_tendsto_atTop
    have h := ((hInv ((N : ℝ) + 1)).const_mul (1 / 2)).add
      ((hInv ((N : ℝ) + 2)).const_mul (3 / 2))
    rw [mul_zero, mul_zero, add_zero] at h
    apply h.congr'
    filter_upwards with k
    simp only [remainder, Nat.cast_add]
    rw [show (k : ℝ) + (N + 1 : ℝ) = (k : ℝ) + N + 1 by ring,
      show (k : ℝ) + (N + 2 : ℝ) = (k : ℝ) + N + 2 by ring]
    simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  have hPartial (K : ℕ) :
      (∑ k ∈ Finset.range K, (remainder (k + N) - remainder (k + 1 + N))) =
        remainder N - remainder (K + N) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  change HasSum (fun k => remainder (k + N) - remainder (k + 1 + N)) (remainder N)
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun k =>
    sub_nonneg.mpr (by simpa only [Nat.add_right_comm] using hDecreasing (k + N))) _).mpr ?_
  simp_rw [hPartial]
  simpa only [sub_zero] using (tendsto_const_nhds.sub hTendsto :
    Tendsto (fun k => remainder N - remainder (k + N)) atTop (𝓝 (remainder N - 0)))

/-- 数値評価に使う対数差の級数は収束し、残差は望遠和で評価できる。 -/
private theorem hasSum_geometricBenchmark_and_remainder :
    let increment (k : ℕ) := 2 * Real.log (1 + 1 / ((k : ℝ) + 1)) / ((k : ℝ) + 3)
    HasSum increment geometricBenchmarkC0 ∧
      ∀ N : ℕ, geometricBenchmarkC0 < (∑ k ∈ Finset.range N, increment k) +
        1 / (2 * ((N : ℝ) + 1)) + 3 / (2 * ((N : ℝ) + 2)) := by
  let increment (k : ℕ) := 2 * Real.log (1 + 1 / ((k : ℝ) + 1)) / ((k : ℝ) + 3)
  let remainder (k : ℕ) := 1 / (2 * ((k : ℝ) + 1)) + 3 / (2 * ((k : ℝ) + 2))
  have hNonneg (k : ℕ) : 0 ≤ increment k := by
    dsimp [increment]
    apply div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg ?_)) (by positivity)
    exact le_add_of_nonneg_right (by positivity)
  have hLt (k : ℕ) : increment k < remainder k - remainder (k + 1) := by
    calc
      _ < (2 * ((1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 2)) / 2)) / ((k : ℝ) + 3) :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (log_one_add_inv_lt_trapezoid k)
          (by norm_num)) (by positivity)
      _ = _ := by
        simp only [remainder, Nat.cast_add, Nat.cast_one]
        have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
        have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
        have h3 : (k : ℝ) + 3 ≠ 0 := by positivity
        rw [show (k : ℝ) + 1 + 1 = k + 2 by ring, show (k : ℝ) + 1 + 2 = k + 3 by ring]
        field_simp
        ring
  have hMajor (N : ℕ) :
      HasSum (fun k => remainder (k + N) - remainder (k + N + 1)) (remainder N) := by
    simpa only [Nat.add_right_comm] using hasSum_geometric_remainder N
  have hSummable : Summable increment :=
    (hMajor 0).summable.of_nonneg_of_le hNonneg (fun k => (hLt k).le)
  let original (k : ℕ) := 2 * Real.log (k + 1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ))
  let boundary (k : ℕ) := 2 * Real.log (k + 1 : ℝ) / (k + 2 : ℝ)
  have hStep (k : ℕ) : original k = increment k + boundary k - boundary (k + 1) := by
    have h1 : 0 < (k : ℝ) + 1 := by positivity
    have h2 : 0 < (k : ℝ) + 2 := by positivity
    have h3 : 0 < (k : ℝ) + 3 := by positivity
    have hArg : 1 + 1 / ((k : ℝ) + 1) = ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
      field_simp
      ring
    simp only [original, increment, boundary, Nat.cast_add, Nat.cast_one]
    rw [hArg, Real.log_div h2.ne' h1.ne', show (k : ℝ) + 1 + 1 = k + 2 by ring,
      show (k : ℝ) + 1 + 2 = k + 3 by ring]
    field_simp
    ring
  have hPartial (K : ℕ) :
      (∑ k ∈ Finset.range K, original k) = (∑ k ∈ Finset.range K, increment k) - boundary K := by
    induction K with
    | zero => simp [boundary]
    | succ K ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, hStep]
      ring
  -- 有限部分和の差に現れる境界項は、極限で消える。
  have hBoundary : Tendsto boundary atTop (𝓝 0) := by
    have hAtTop : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have hUpper := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hAtTop).const_mul (2 : ℝ)
    rw [mul_zero] at hUpper
    apply squeeze_zero (fun k => ?_) (fun k => ?_) hUpper
    · exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by
        exact le_add_of_nonneg_left (Nat.cast_nonneg k)))) (by positivity)
    · have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      dsimp [boundary, Function.comp_def]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_left
        (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) (by linarith) (by linarith)
  have hOriginal : HasSum original (∑' k, increment k) := by
    have hSign (k : ℕ) : 0 ≤ original k :=
      div_nonneg (mul_nonneg (by norm_num)
        (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg k)))) (by positivity)
    apply (hasSum_iff_tendsto_nat_of_nonneg hSign _).mpr
    simp_rw [hPartial]
    simpa only [sub_zero] using hSummable.hasSum.tendsto_sum_nat.sub hBoundary
  have hC0 : geometricBenchmarkC0 = ∑' k, increment k := hOriginal.tsum_eq
  refine ⟨hC0 ▸ hSummable.hasSum, ?_⟩
  intro N
  have hTail : Summable (fun k => increment (k + N)) :=
    (summable_nat_add_iff N).mpr hSummable
  have hTailLt := Summable.tsum_lt_tsum (i := 0) (fun k => (hLt (k + N)).le)
    (hLt (0 + N)) hTail (hMajor N).summable
  rw [(hMajor N).tsum_eq] at hTailLt
  rw [hC0, ← hSummable.sum_add_tsum_nat_add N]
  have h := add_lt_add_right hTailLt (∑ k ∈ Finset.range N, increment k)
  dsimp only [remainder] at h
  rwa [← add_assoc] at h

/-- 最初の `N` 項と、付録Bの残差上界によって `C₀` を上から抑える。 -/
private theorem geometricBenchmarkC0_lt_partialSum_add_remainder (N : ℕ) (hN : 0 < N) :
    geometricBenchmarkC0 <
      (∑ k ∈ Finset.range N, 2 * Real.log (1 + 1 / ((k : ℝ) + 1)) / ((k : ℝ) + 3)) +
        1 / (2 * ((N : ℝ) + 1)) + 3 / (2 * ((N : ℝ) + 2)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  exact hasSum_geometricBenchmark_and_remainder.2 (k + 1)

end StableMatchingBounds

open Filter Topology Asymptotics

open scoped BigOperators

namespace StableMatchingBounds

end StableMatchingBounds

open Filter Topology Asymptotics

open scoped BigOperators

open StableMatchingBounds


theorem solution
    (k : ℕ) (hk : k ≤ 6) :
    geometricBenchmarkC0 - (k : ℝ) * savingDelta 2 <
      (geometricBenchmarkSubDeltaTwoUpperCertificate k : ℝ) := by
  let geometricTerm (i : ℕ) :=
    let j : ℝ := (i : ℝ) + 1
    2 * Real.log (1 + 1 / j) / (j + 2)
  let deltaTerm (i : ℕ) :=
    let j : ℝ := (i : ℝ) + 2
    2 * Real.log (1 + 1 / j) / ((j + 1) * (j + 2) * (j + 3))
  let coefficient (j : ℝ) := (2 / (j + 2)) * (1 - (k : ℝ) / ((j + 1) * (j + 3)))
  have hGeometric :
      geometricBenchmarkC0 < (∑ i ∈ Finset.range 24, geometricTerm i) + 101 / 1300 := by
    convert geometricBenchmarkC0_lt_partialSum_add_remainder 24 (by decide) using 1
    simp only [geometricTerm, show ∀ i : ℕ, (i : ℝ) + 1 + 2 = (i : ℝ) + 3 by
      intro i
      ring]
    ring
  have hDelta :
      (∑ i ∈ Finset.range 23, deltaTerm i) + 1 / 29484 < savingDelta 2 := by
    convert partialSum_add_remainder_lt_savingDelta_two 24 (by decide) using 1
    norm_num [deltaTerm]
  have hHead : geometricTerm 0 = (2 / 3 : ℝ) * Real.log 2 := by
    norm_num [geometricTerm]
    ring
  have hSplit : (∑ i ∈ Finset.range 24, geometricTerm i) =
      (2 / 3 : ℝ) * Real.log 2 + ∑ i ∈ Finset.range 23, geometricTerm (i + 1) := by
    rw [Finset.sum_range_succ', hHead, add_comm]
  have hCombine :
      (∑ i ∈ Finset.range 23, geometricTerm (i + 1)) -
        (∑ i ∈ Finset.range 23, (k : ℝ) * deltaTerm i) =
      ∑ i ∈ Finset.range 23,
        let j : ℝ := (i : ℝ) + 2
        coefficient j * Real.log (1 + 1 / j) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [geometricTerm, deltaTerm, coefficient, Nat.cast_add, Nat.cast_one]
    rw [show (i : ℝ) + 1 + 1 = (i : ℝ) + 2 by ring]
    field_simp
  have hCombined : geometricBenchmarkC0 - (k : ℝ) * savingDelta 2 <
      (2 / 3 : ℝ) * Real.log 2 +
        (∑ i ∈ Finset.range 23,
          let j : ℝ := (i : ℝ) + 2
          coefficient j * Real.log (1 + 1 / j)) +
        101 / 1300 - (k : ℝ) / 29484 := by
    calc
      _ < ((∑ i ∈ Finset.range 24, geometricTerm i) + 101 / 1300) -
          (k : ℝ) * ((∑ i ∈ Finset.range 23, deltaTerm i) + 1 / 29484) :=
        (sub_lt_sub_right hGeometric _).trans_le
          (sub_le_sub_left (mul_le_mul_of_nonneg_left hDelta.le (Nat.cast_nonneg k)) _)
      _ = _ := by
        rw [hSplit, mul_add, Finset.mul_sum]
        linarith only [hCombine]
  have hCoefficient (i : ℕ) : 0 ≤ coefficient ((i : ℝ) + 2) := by
    let j : ℝ := (i : ℝ) + 2
    have hj : 2 ≤ j := le_add_of_nonneg_left (Nat.cast_nonneg i)
    have hkReal : (k : ℝ) ≤ 6 := by exact_mod_cast hk
    change 0 ≤ (2 / (j + 2)) * (1 - (k : ℝ) / ((j + 1) * (j + 3)))
    apply mul_nonneg (by positivity)
    apply sub_nonneg.mpr ((div_le_one (by positivity)).mpr ?_)
    calc
      (k : ℝ) ≤ 6 := hkReal
      _ ≤ (3 : ℝ) * 5 := by norm_num
      _ ≤ (j + 1) * (j + 3) := by gcongr <;> linarith
  have hApprox :
      (∑ i ∈ Finset.range 23,
        let j : ℝ := (i : ℝ) + 2
        coefficient j * Real.log (1 + 1 / j)) ≤
      ∑ i ∈ Finset.range 23,
        coefficient ((i : ℝ) + 2) *
          (logApproxUpper 6 (1 + 1 / ((i : ℚ) + 2)) : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    have hLog := (logApprox_bounds 6 (1 + 1 / ((i : ℚ) + 2))
      (lt_add_of_pos_right 1 (by positivity))).2.le
    push_cast at hLog
    exact mul_le_mul_of_nonneg_left hLog (hCoefficient i)
  have hLogTwo := (logApprox_bounds 6 (2 : ℚ) (by norm_num)).2.le
  norm_num at hLogTwo
  apply hCombined.trans_le
  unfold geometricBenchmarkSubDeltaTwoUpperCertificate
  push_cast
  simp only [coefficient] at hApprox ⊢
  linarith only [hApprox, hLogTwo]
