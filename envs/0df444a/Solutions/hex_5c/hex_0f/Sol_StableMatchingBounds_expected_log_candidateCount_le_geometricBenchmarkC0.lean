-- Prove2me | solution 1 for StableMatchingBounds.expected_log_candidateCount_le_geometricBenchmarkC0
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:16:09.032091+00:00
-- url     : https://prove2.me/submissions/42213c91-6c96-410a-93f3-c735e2363a5d

import Mathlib
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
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
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Notation
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_bd.hex_75.Def_StableMatchingBounds_ConeCandidates_SupportSize
import Definitions.hex_cc.hex_61.Def_StableMatchingBounds_ConeCandidates_UnrevealedDepth
import Definitions.hex_97.hex_f9.Def_StableMatchingBounds_Cone_Execution
import Definitions.hex_a7.hex_03.Def_StableMatchingBounds_Cone_PartnerChanges
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
import Definitions.hex_b6.hex_61.Def_StableMatchingBounds_GeometricBenchmark_WitnessSeparation
import Definitions.hex_11.hex_4d.Def_StableMatchingBounds_Numerics_GeometricBenchmark
import Definitions.hex_ff.hex_1b.Def_StableMatchingBounds_Numerics_LogApproximation
import Definitions.hex_e7.hex_a7.Def_StableMatchingBounds_Preliminaries_Boundary
import Definitions.hex_49.hex_8b.Def_StableMatchingBounds_Preliminaries_FiniteEntropy
import Definitions.hex_ff.hex_27.Def_StableMatchingBounds_Preliminaries_OutwardOrder
import Definitions.hex_80.hex_bc.Def_StableMatchingBounds_Reveal
import Definitions.hex_54.hex_fa.Def_StableMatchingBounds_Reveal_Distribution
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
import Theorems.hex_73.hex_99.Thm_StableMatchingBounds_ae_injective_revealPriority
import Theorems.hex_44.hex_49.Thm_StableMatchingBounds_average_geometricLogExpectation_eq_geometricBenchmarkC0
import Theorems.hex_17.hex_58.Thm_StableMatchingBounds_candidateCount_le_one_add_maxUnrevealedDepth
import Theorems.hex_0d.hex_45.Thm_StableMatchingBounds_expected_logOneAddDepths_independent_le_geometricLogExpectation
import Theorems.hex_1d.hex_0c.Thm_StableMatchingBounds_expected_logOneAddDepths_le_independent
import Theorems.hex_8a.hex_64.Thm_StableMatchingBounds_geometricLogExpectation_eq_tsum
import Theorems.hex_71.hex_b1.Thm_StableMatchingBounds_integrable_logOneAddDepths
import Theorems.hex_c4.hex_2c.Thm_StableMatchingBounds_integrable_log_candidateCount
import Theorems.hex_89.hex_d7.Thm_StableMatchingBounds_integral_geometric_weight

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace StableMatchingBounds

/-- 固定した成功確率で現れる級数の各項は非負である。 -/
private theorem geometricLog_term_nonneg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    0 ≤ (k + 1 : ℝ) * x ^ 2 * (1 - x) ^ k * Real.log (k + 1 : ℝ) :=
  mul_nonneg
    (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg x))
      (pow_nonneg (sub_nonneg.mpr hx.2.le) _))
    (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg k)))

/-- 幾何分布ベンチマークの級数の各項は非負である。 -/
private theorem geometricBenchmark_term_nonneg (k : ℕ) :
    0 ≤ 2 * Real.log (k + 1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ)) := by
  have hk : 1 ≤ (k + 1 : ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg k)
  exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hk)) (by positivity)

/-- 幾何分布ベンチマークの級数は収束する。 -/
private theorem summable_geometricBenchmark_terms :
    Summable (fun k : ℕ =>
      2 * Real.log (k + 1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ))) := by
  have hMajor : Summable (fun k : ℕ => 4 * ((k + 1 : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
    have hPower := Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 3 / 2 by norm_num)
    have hShift := (summable_nat_add_iff 1).mpr hPower
    simpa only [Nat.cast_add, Nat.cast_one] using hShift.mul_left (4 : ℝ)
  apply hMajor.of_nonneg_of_le geometricBenchmark_term_nonneg
  intro k
  let j : ℝ := k + 1
  have hj : 0 < j := by dsimp [j]; positivity
  have hj' : 1 ≤ j := le_add_of_nonneg_left (Nat.cast_nonneg k)
  have hLog := Real.log_le_rpow_div (x := j) hj.le (show (0 : ℝ) < 1 / 2 by norm_num)
  calc
    2 * Real.log (k + 1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ)) =
        2 * Real.log j / ((j + 1) * (j + 2)) := by
      dsimp [j]
      ring_nf
    _ ≤ 2 * Real.log j / (j * j) :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (Real.log_nonneg hj'))
        (mul_pos hj hj) (mul_le_mul (by linarith) (by linarith) hj.le (by linarith))
    _ ≤ 4 * j ^ (1 / 2 : ℝ) / (j * j) := by
      apply div_le_div_of_nonneg_right _ (mul_nonneg hj.le hj.le)
      linarith
    _ = 4 * (j ^ (3 / 2 : ℝ))⁻¹ := by
      rw [show j * j = j ^ (2 : ℝ) by rw [Real.rpow_two, pow_two], mul_div_assoc,
        ← Real.rpow_sub hj, show (1 / 2 : ℝ) - 2 = -(3 / 2) by norm_num, Real.rpow_neg hj.le]

/-- 成功確率を固定すると、期待値の級数は収束する。 -/
private theorem summable_geometricLog_terms {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun k : ℕ => (k + 1 : ℝ) * x ^ 2 * (1 - x) ^ k * Real.log (k + 1 : ℝ)) := by
  let q := 1 - x
  have hq : 0 < q := sub_pos.mpr hx.2
  have hqNorm : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg hq.le]
    dsimp [q]
    linarith [hx.1]
  have hPolynomial := summable_pow_mul_geometric_of_norm_lt_one 2 hqNorm
  have hShift := (summable_nat_add_iff 1).mpr hPolynomial
  have hMajor : Summable (fun k : ℕ => (k + 1 : ℝ) ^ 2 * q ^ k) := by
    apply (hShift.mul_right q⁻¹).congr
    intro k
    simp only [Nat.cast_add, Nat.cast_one]
    rw [pow_succ q k, mul_assoc, mul_assoc, mul_inv_cancel₀ hq.ne', mul_one]
  apply hMajor.of_nonneg_of_le (geometricLog_term_nonneg hx)
  intro k
  let j : ℝ := k + 1
  have hj : 0 < j := by dsimp [j]; positivity
  have hxSquared : x ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2.le) (add_nonneg hx.1.le zero_le_one)]
  have hLog : Real.log j ≤ j :=
    (Real.log_le_sub_one_of_pos hj).trans (sub_le_self _ zero_le_one)
  change j * x ^ 2 * q ^ k * Real.log j ≤ j ^ 2 * q ^ k
  calc
    j * x ^ 2 * q ^ k * Real.log j ≤ j * x ^ 2 * q ^ k * j :=
      mul_le_mul_of_nonneg_left hLog
        (mul_nonneg (mul_nonneg hj.le (sq_nonneg x)) (pow_nonneg hq.le _))
    _ ≤ j * 1 * q ^ k * j := by gcongr
    _ = j ^ 2 * q ^ k := by ring

/-- 優先度についての平均は可積分で、原稿の収束級数に等しい。 -/
private theorem geometricLogExpectation_integrable_and_average :
    Integrable geometricLogExpectation ((volume : Measure ℝ).restrict (Set.Icc 0 1)) ∧
      ((volume : Measure ℝ).restrict (Set.Icc 0 1))[geometricLogExpectation] =
        geometricBenchmarkC0 := by
  let μ := (volume : Measure ℝ).restrict (Set.Icc 0 1)
  let term (k : ℕ) (x : ℝ) := (k + 1 : ℝ) * x ^ 2 * (1 - x) ^ k * Real.log (k + 1 : ℝ)
  have hInside : ∀ᵐ x ∂μ, x ∈ Set.Ioo (0 : ℝ) 1 := by
    change ∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) 1), x ∈ Set.Ioo (0 : ℝ) 1
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)))]
    exact ae_restrict_mem measurableSet_Ioo
  have hContinuous (k : ℕ) : Continuous (term k) := by
    unfold term
    fun_prop
  have hInt (k : ℕ) : Integrable (term k) μ := (hContinuous k).integrableOn_Icc
  have hOfReal :
      (fun x => ENNReal.ofReal (geometricLogExpectation x)) =ᵐ[μ]
        (fun x => ∑' k, ENNReal.ofReal (term k x)) := by
    filter_upwards [hInside] with x hx
    rw [geometricLogExpectation_eq_tsum hx]
    exact ENNReal.ofReal_tsum_of_nonneg (geometricLog_term_nonneg hx) (summable_geometricLog_terms hx)
  have hNonneg : 0 ≤ᵐ[μ] geometricLogExpectation := by
    filter_upwards [hInside] with x hx
    change 0 ≤ geometricLogExpectation x
    rw [geometricLogExpectation_eq_tsum hx]
    exact tsum_nonneg (geometricLog_term_nonneg hx)
  have hMeasTerm (k : ℕ) : Measurable (fun x => ENNReal.ofReal (term k x)) :=
    (hContinuous k).measurable.ennreal_ofReal
  have hMeasOfReal : AEMeasurable (fun x => ENNReal.ofReal (geometricLogExpectation x)) μ :=
    (Measurable.ennreal_tsum hMeasTerm).aemeasurable.congr hOfReal.symm
  have hMeas : AEStronglyMeasurable geometricLogExpectation μ :=
    hMeasOfReal.ennreal_toReal.aestronglyMeasurable.congr
      (hNonneg.mono fun x hx => ENNReal.toReal_ofReal hx)
  have hTermIntegral (k : ℕ) :
      (∫ x, term k x ∂μ) =
        2 * Real.log (k + 1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ)) := by
    have hFactor : term k = fun x => ((k + 1 : ℝ) * Real.log (k + 1 : ℝ)) *
        (x ^ 2 * (1 - x) ^ k) := by
      funext x
      unfold term
      ring
    rw [hFactor, integral_const_mul]
    change ((k + 1 : ℝ) * Real.log (k + 1 : ℝ)) *
        (∫ x in Set.Icc (0 : ℝ) 1, x ^ 2 * (1 - x) ^ k) = _
    rw [integral_geometric_weight]
    have h1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have h2 : (k + 2 : ℝ) ≠ 0 := by positivity
    have h3 : (k + 3 : ℝ) ≠ 0 := by positivity
    field_simp
  have hLIntegral :
      (∫⁻ x, ENNReal.ofReal (geometricLogExpectation x) ∂μ) =
        ENNReal.ofReal geometricBenchmarkC0 := by
    rw [lintegral_congr_ae hOfReal, lintegral_tsum (fun k => (hMeasTerm k).aemeasurable)]
    have hCast (k : ℕ) : (∫⁻ x, ENNReal.ofReal (term k x) ∂μ) =
        ENNReal.ofReal (∫ x, term k x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hInt k)
        (hInside.mono fun _ hx => geometricLog_term_nonneg hx k)).symm
    simp_rw [hCast, hTermIntegral]
    unfold geometricBenchmarkC0
    exact (ENNReal.ofReal_tsum_of_nonneg geometricBenchmark_term_nonneg
      summable_geometricBenchmark_terms).symm
  refine ⟨⟨hMeas, (hasFiniteIntegral_iff_ofReal hNonneg).mpr ?_⟩, ?_⟩
  · rw [hLIntegral]
    exact ENNReal.ofReal_lt_top
  · change (∫ x, geometricLogExpectation x ∂μ) = geometricBenchmarkC0
    rw [integral_eq_lintegral_of_nonneg_ae hNonneg hMeas, hLIntegral]
    exact ENNReal.toReal_ofReal (tsum_nonneg geometricBenchmark_term_nonneg)

/-- 優先度について積分する対数期待値は可積分である。 -/
private theorem integrable_geometricLogExpectation :
    Integrable geometricLogExpectation ((volume : Measure ℝ).restrict (Set.Icc 0 1)) :=
  geometricLogExpectation_integrable_and_average.1

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped BigOperators

namespace StableMatchingBounds

set_option maxHeartbeats 800000 in
/-- 1座標と残りの優先度に積測度を分け、固定した座標ごとに積分する。 -/
private theorem revealPriorityMeasureWithFixed_integrable_and_integral
    {n : ℕ} {smp : SMP n} (m : smp.Man) {f : RevealPriority smp → ℝ}
    (hf : Integrable f (revealPriorityMeasure smp)) :
    let unitInterval := (volume : Measure ℝ).restrict (Set.Icc 0 1)
    Integrable (fun x => (revealPriorityMeasureWithFixed m x)[f]) unitInterval ∧
      (revealPriorityMeasure smp)[f] =
        unitInterval[fun x => (revealPriorityMeasureWithFixed m x)[f]] := by
  classical
  let unitInterval := (volume : Measure ℝ).restrict (Set.Icc 0 1)
  letI : IsProbabilityMeasure unitInterval := unitInterval_isProbabilityMeasure
  letI : Unique {v : smp.Man // v = m} :=
    { default := ⟨m, rfl⟩, uniq := fun v => Subtype.ext v.property }
  letI : Fintype {v : smp.Man // v = m} := Subtype.fintype (fun v => v = m)
  let rest := {v : smp.Man // v ≠ m} → ℝ
  let ν : Measure rest := Measure.pi fun _ : {v : smp.Man // v ≠ m} => unitInterval
  letI : IsProbabilityMeasure ν := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : {v : smp.Man // v ≠ m} => unitInterval))
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : smp.Man => ℝ) (fun v => v = m)
  let head := MeasurableEquiv.funUnique {v : smp.Man // v = m} ℝ
  let e : RevealPriority smp ≃ᵐ ℝ × rest :=
    split.trans (MeasurableEquiv.prodCongr head (MeasurableEquiv.refl rest))
  have hSplit (a : Measure ℝ) [IsProbabilityMeasure a] :
      MeasurePreserving e (Measure.pi fun v : smp.Man => if v = m then a else unitInterval)
        (a.prod ν) := by
    let coord (v : smp.Man) : Measure ℝ := if v = m then a else unitInterval
    letI (v : smp.Man) : IsProbabilityMeasure (coord v) := by
      unfold coord
      split <;> infer_instance
    have hPi : MeasurePreserving split (Measure.pi coord)
        ((Measure.pi fun v : {v : smp.Man // v = m} => coord v.val).prod
          (Measure.pi fun v : {v : smp.Man // v ≠ m} => coord v.val)) :=
      measurePreserving_piEquivPiSubtypeProd coord (fun v => v = m)
    have hFirst :
        (Measure.pi fun v : {v : smp.Man // v = m} => coord v.val) =
          (Measure.pi fun _ : {v : smp.Man // v = m} => a) := by
      congr 1
      funext v
      simp [coord, v.property]
    have hRest : (Measure.pi fun v : {v : smp.Man // v ≠ m} => coord v.val) = ν := by
      unfold ν
      congr 1
      funext v
      simp [coord, v.property]
    have hHead : MeasurePreserving head (Measure.pi fun _ : {v : smp.Man // v = m} => a) a :=
      measurePreserving_piUnique (fun _ : {v : smp.Man // v = m} => a)
    rw [hFirst, hRest] at hPi
    exact (hHead.prod (MeasurePreserving.id ν)).comp hPi
  have hFull : MeasurePreserving e (revealPriorityMeasure smp) (unitInterval.prod ν) := by
    simpa [revealPriorityMeasure, unitInterval] using hSplit unitInterval
  have hFixed (x : ℝ) :
      MeasurePreserving e (revealPriorityMeasureWithFixed m x) ((Measure.dirac x).prod ν) :=
    hSplit (Measure.dirac x)
  let F := f ∘ e.symm
  have hF : Integrable F (unitInterval.prod ν) :=
    ((MeasurePreserving.symm e hFull).integrable_comp_emb e.symm.measurableEmbedding).mpr hf
  have hFiber (x : ℝ) : (revealPriorityMeasureWithFixed m x)[f] = ∫ y, F (x, y) ∂ν := by
    calc
      _ = ∫ z, F z ∂((Measure.dirac x).prod ν) :=
        ((MeasurePreserving.symm e (hFixed x)).integral_comp' f).symm
      _ = _ := by
        rw [Measure.dirac_prod]
        exact (MeasurableEmbedding.id.prodMk_left x).integral_map F
  change Integrable (fun x => (revealPriorityMeasureWithFixed m x)[f]) unitInterval ∧
    (revealPriorityMeasure smp)[f] =
      unitInterval[fun x => (revealPriorityMeasureWithFixed m x)[f]]
  simp_rw [hFiber]
  refine ⟨hF.integral_prod_left, ?_⟩
  calc
    _ = ∫ z, F z ∂(unitInterval.prod ν) :=
      ((MeasurePreserving.symm e hFull).integral_comp' f).symm
    _ = _ := integral_prod F hF

/-- 固定座標ごとの期待値は、その座標の一様分布について可積分である。 -/
private theorem integrable_expected_revealPriorityMeasureWithFixed
    {n : ℕ} {smp : SMP n} (m : smp.Man)
    {f : RevealPriority smp → ℝ}
    (hf : Integrable f (revealPriorityMeasure smp)) :
    Integrable (fun x => (revealPriorityMeasureWithFixed m x)[f])
      ((volume : Measure ℝ).restrict (Set.Icc 0 1)) :=
  (revealPriorityMeasureWithFixed_integrable_and_integral m hf).1

/-- 全優先度の期待値は、1座標を固定した期待値の一様平均に等しい。 -/
private theorem integral_revealPriorityMeasure_eq_integral_withFixed
    {n : ℕ} {smp : SMP n} (m : smp.Man)
    {f : RevealPriority smp → ℝ}
    (hf : Integrable f (revealPriorityMeasure smp)) :
    (revealPriorityMeasure smp)[f] =
      ((volume : Measure ℝ).restrict (Set.Icc 0 1))[fun x =>
        (revealPriorityMeasureWithFixed m x)[f]] :=
  (revealPriorityMeasureWithFixed_integrable_and_integral m hf).2

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace StableMatchingBounds

/-- 固定した優先度の下で、実際の深度の対数和の期待値は幾何分布の基準値以下である。 -/
private theorem expected_logOneAddDepths_le_geometricLogExpectation
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (m : smp.Man)
    (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (revealPriorityMeasureWithFixed m x)[fun U =>
      Cone.logOneAddDepths D U U m] ≤ geometricLogExpectation x :=
  (expected_logOneAddDepths_le_independent D m x).trans
    (expected_logOneAddDepths_independent_le_geometricLogExpectation D m x hx)

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped BigOperators

namespace StableMatchingBounds

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped BigOperators

open StableMatchingBounds


theorem solution
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (m : smp.Man) :
    (revealPriorityMeasure smp)[fun U =>
      Real.log (candidateCount D U m : ℝ)] ≤ geometricBenchmarkC0 := by
  let μ := revealPriorityMeasure smp
  let unitInterval := (volume : Measure ℝ).restrict (Set.Icc 0 1)
  let score (U : RevealPriority smp) := Cone.logOneAddDepths D U U m
  have hScore : Integrable score μ :=
    integrable_logOneAddDepths μ D m measurable_id measurable_id
  have hCandidate :
      (fun U : RevealPriority smp => Real.log (candidateCount D U m : ℝ)) ≤ᶠ[ae μ] score := by
    change ∀ᵐ U ∂μ, Real.log (candidateCount D U m : ℝ) ≤ score U
    filter_upwards [ae_injective_revealPriority smp] with U hU
    apply Real.log_le_log (by exact_mod_cast candidateCount_pos D U m)
    change (candidateCount D U m : ℝ) ≤
      1 + (Cone.maxUnrevealedDepth D .backward U m : ℝ) +
        (Cone.maxUnrevealedDepth D .forward U m : ℝ)
    exact_mod_cast candidateCount_le_one_add_maxUnrevealedDepth D U m hU
  have hInside : ∀ᵐ x ∂unitInterval, x ∈ Set.Ioo (0 : ℝ) 1 := by
    unfold unitInterval
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hFixed :
      (fun x => (revealPriorityMeasureWithFixed m x)[score])
        ≤ᶠ[ae unitInterval] geometricLogExpectation := by
    change ∀ᵐ x ∂unitInterval,
      (revealPriorityMeasureWithFixed m x)[score] ≤ geometricLogExpectation x
    filter_upwards [hInside] with x hx
    exact expected_logOneAddDepths_le_geometricLogExpectation D m x hx
  have hBound :
      (∫ x, (revealPriorityMeasureWithFixed m x)[score] ∂unitInterval) ≤
        ∫ x, geometricLogExpectation x ∂unitInterval :=
    integral_mono_ae (integrable_expected_revealPriorityMeasureWithFixed m hScore)
      integrable_geometricLogExpectation hFixed
  rw [average_geometricLogExpectation_eq_geometricBenchmarkC0] at hBound
  have hScoreBound : μ[score] ≤ geometricBenchmarkC0 := by
    rw [integral_revealPriorityMeasure_eq_integral_withFixed m hScore]
    exact hBound
  exact (integral_mono_ae (g := score) (integrable_log_candidateCount D m) hScore hCandidate).trans
    hScoreBound
