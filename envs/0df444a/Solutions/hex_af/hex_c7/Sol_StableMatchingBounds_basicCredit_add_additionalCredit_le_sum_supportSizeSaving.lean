-- Prove2me | solution 1 for StableMatchingBounds.basicCredit_add_additionalCredit_le_sum_supportSizeSaving
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:35:16.033955+00:00
-- url     : https://prove2.me/submissions/ce2b5ca1-97da-4d14-90ff-df2c42fa221f

import Mathlib
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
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
import Definitions.hex_af.hex_fc.Def_StableMatchingBounds_AdditiveSavings_IntegratedSavings
import Definitions.hex_64.hex_0a.Def_StableMatchingBounds_AdditiveSavings_SupportSavings
import Definitions.hex_22.hex_c6.Def_StableMatchingBounds_AdditiveSavings_TailDeficit
import Definitions.hex_37.hex_19.Def_StableMatchingBounds_BasicSavings_BasicCredit
import Definitions.hex_91.hex_05.Def_StableMatchingBounds_BasicSavings_Image
import Definitions.hex_d7.hex_dc.Def_StableMatchingBounds_BasicSavings_PartnerPermutation
import Definitions.hex_cf.hex_40.Def_StableMatchingBounds_BasicSavings_Simple
import Definitions.hex_8f.hex_e9.Def_StableMatchingBounds_BasicSavings_ThreePerson
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_bd.hex_75.Def_StableMatchingBounds_ConeCandidates_SupportSize
import Definitions.hex_cc.hex_61.Def_StableMatchingBounds_ConeCandidates_UnrevealedDepth
import Definitions.hex_97.hex_f9.Def_StableMatchingBounds_Cone_Execution
import Definitions.hex_a7.hex_03.Def_StableMatchingBounds_Cone_PartnerChanges
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
import Definitions.hex_b6.hex_61.Def_StableMatchingBounds_GeometricBenchmark_WitnessSeparation
import Definitions.hex_18.hex_57.Def_StableMatchingBounds_LocalCharging_Credit
import Definitions.hex_a3.hex_29.Def_StableMatchingBounds_Numerics_CreditBudgets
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
import Theorems.hex_08.hex_eb.Thm_StableMatchingBounds_Cone_kthSupportSize_mono
import Theorems.hex_50.hex_af.Thm_StableMatchingBounds_basicCredit_le_supportSizeSaving_one_add_two
import Theorems.hex_ab.hex_24.Thm_StableMatchingBounds_creditBudget_inequalities
import Theorems.hex_89.hex_d7.Thm_StableMatchingBounds_integral_geometric_weight
import Theorems.hex_4b.hex_8a.Thm_StableMatchingBounds_savingDelta_sub_succ
import Theorems.hex_c9.hex_78.Thm_StableMatchingBounds_tailDeficitWeight_eq_tsum

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace StableMatchingBounds

/-- 正の深さにおける対数の増分は、零以上 `log 2` 以下である。 -/
private theorem logRatio_bounds {k : ℕ} (hk : 0 < k) (g : ℕ) :
    0 ≤ Real.log (((g : ℝ) + k + 1) / ((g : ℝ) + k)) ∧
      Real.log (((g : ℝ) + k + 1) / ((g : ℝ) + k)) ≤ Real.log 2 := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hg : 0 ≤ (g : ℝ) := Nat.cast_nonneg g
  have hDenom : 0 < (g : ℝ) + k := by linarith
  have hLower : 1 ≤ ((g : ℝ) + k + 1) / ((g : ℝ) + k) :=
    (le_div_iff₀ hDenom).mpr (by linarith)
  have hUpper : ((g : ℝ) + k + 1) / ((g : ℝ) + k) ≤ 2 :=
    (div_le_iff₀ hDenom).mpr (by linarith)
  exact ⟨Real.log_nonneg hLower, Real.log_le_log (zero_lt_one.trans_le hLower) hUpper⟩

/-- 対数の増分は、どの確率測度に関しても可積分である。 -/
private theorem integrable_logRatio (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 0 < k) :
    Integrable (fun g : ℕ => Real.log (((g : ℝ) + k + 1) / ((g : ℝ) + k))) μ := by
  have hMeas : Measurable (fun g : ℕ =>
      Real.log (((g : ℝ) + k + 1) / ((g : ℝ) + k))) := Measurable.of_discrete
  apply (integrable_const (Real.log 2)).mono' hMeas.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun g => by
    rw [Real.norm_of_nonneg (logRatio_bounds hk g).1]
    exact (logRatio_bounds hk g).2

/-- 正の深さの重みは非負であり、`log 2` 以下である。 -/
private theorem tailDeficitWeight_bounds
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 0 < k) :
    0 ≤ tailDeficitWeight x k ∧ tailDeficitWeight x k ≤ Real.log 2 := by
  rw [tailDeficitWeight, dif_pos hx]
  let μ := geometricMeasure ⟨x, hx.1.le, hx.2.le⟩
  letI : IsProbabilityMeasure μ := inferInstance
  refine ⟨integral_nonneg (fun g => (logRatio_bounds hk g).1), ?_⟩
  have h := integral_mono (integrable_logRatio μ hk)
    (integrable_const (Real.log 2)) (fun g => (logRatio_bounds hk g).2)
  simpa [Measure.real_def] using h

end StableMatchingBounds

open MeasureTheory

open scoped ENNReal

namespace StableMatchingBounds

/-- 重み付き積分を項別に計算し、可積分性と積分値の級数表示を得る。 -/
private theorem integral_mul_pow_tailDeficitWeight_aux (d r : ℕ) (hd : 0 < d) :
    let coefficient (i : ℕ) :=
      2 * Real.log (((d : ℝ) + i + 1) / ((d : ℝ) + i)) /
        (((r : ℝ) + i + 1) * ((r : ℝ) + i + 2) * ((r : ℝ) + i + 3))
    Summable coefficient ∧
      IntegrableOn (fun x : ℝ => x * (1 - x) ^ r * tailDeficitWeight x d) (Set.Icc 0 1) ∧
      (∫ x in Set.Icc (0 : ℝ) 1, x * (1 - x) ^ r * tailDeficitWeight x d) =
        ∑' i, coefficient i := by
  let μ := (volume : Measure ℝ).restrict (Set.Icc 0 1)
  let logRatio (i : ℕ) := Real.log (((d : ℝ) + i + 1) / ((d : ℝ) + i))
  let term (i : ℕ) (x : ℝ) := x ^ 2 * (1 - x) ^ (r + i) * logRatio i
  let coefficient (i : ℕ) := 2 * logRatio i /
    (((r : ℝ) + i + 1) * ((r : ℝ) + i + 2) * ((r : ℝ) + i + 3))
  let f (x : ℝ) := x * (1 - x) ^ r * tailDeficitWeight x d
  change Summable coefficient ∧ Integrable f μ ∧ (∫ x, f x ∂μ) = ∑' i, coefficient i
  have hLog (i : ℕ) : 0 ≤ logRatio i ∧ logRatio i ≤ Real.log 2 := by
    have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
    have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
    have hj : 0 < (d : ℝ) + i := by linarith
    have hLower : 1 ≤ ((d : ℝ) + i + 1) / ((d : ℝ) + i) :=
      (le_div_iff₀ hj).mpr (by linarith)
    exact ⟨Real.log_nonneg hLower,
      Real.log_le_log (zero_lt_one.trans_le hLower) ((div_le_iff₀ hj).mpr (by linarith))⟩
  have hCoefficientNonneg (i : ℕ) : 0 ≤ coefficient i :=
    div_nonneg (mul_nonneg (by norm_num) (hLog i).1) (by positivity)
  have hCoefficient : Summable coefficient := by
    have hPower := Real.summable_nat_pow_inv.mpr (show 1 < (2 : ℕ) by decide)
    have hShift := (summable_nat_add_iff 1).mpr hPower
    have hMajor : Summable (fun i : ℕ => (2 * Real.log 2) * ((i + 1 : ℝ) ^ 2)⁻¹) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hShift.mul_left (2 * Real.log 2)
    apply hMajor.of_nonneg_of_le hCoefficientNonneg
    intro i
    rw [← div_eq_mul_inv]
    dsimp only [coefficient]
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hLog i).2 (by norm_num))
      (by positivity)).trans
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
    rw [pow_two]
    calc
      (i + 1 : ℝ) * (i + 1) ≤ ((r : ℝ) + i + 1) * ((r : ℝ) + i + 2) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)
  have hInside : ∀ᵐ x ∂μ, x ∈ Set.Ioo (0 : ℝ) 1 := by
    change ∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) 1), x ∈ Set.Ioo (0 : ℝ) 1
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hContinuous (i : ℕ) : Continuous (term i) := by
    unfold term
    fun_prop
  have hIntegrableTerm (i : ℕ) : Integrable (term i) μ :=
    (hContinuous i).integrableOn_Icc
  have hTermNonneg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (i : ℕ) : 0 ≤ term i x :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (sub_nonneg.mpr hx.2.le) _)) (hLog i).1
  have hSummableTerm {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      Summable (fun i => term i x) := by
    have hq : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
    have hq' : 1 - x < 1 := by linarith [hx.1]
    have hGeo := summable_geometric_of_lt_one hq hq'
    apply (hGeo.mul_left (x ^ 2 * (1 - x) ^ r * Real.log 2)).of_nonneg_of_le
      (hTermNonneg hx)
    intro i
    dsimp only [term]
    rw [pow_add]
    calc
      _ ≤ x ^ 2 * ((1 - x) ^ r * (1 - x) ^ i) * Real.log 2 :=
        mul_le_mul_of_nonneg_left (hLog i).2
          (mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg hq _) (pow_nonneg hq _)))
      _ = _ := by ring
  have hExpansion {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      f x = ∑' i, term i x := by
    dsimp only [f]
    rw [tailDeficitWeight_eq_tsum hx hd, ← tsum_mul_left]
    apply tsum_congr
    intro i
    simp only [term, logRatio, pow_add, add_comm (i : ℝ) (d : ℝ)]
    ring
  have hNonneg : 0 ≤ᵐ[μ] f :=
    hInside.mono fun x hx => by rw [hExpansion hx]; exact tsum_nonneg (hTermNonneg hx)
  have hOfReal : (fun x => ENNReal.ofReal (f x)) =ᵐ[μ]
      (fun x => ∑' i, ENNReal.ofReal (term i x)) := by
    filter_upwards [hInside] with x hx
    rw [hExpansion hx, ENNReal.ofReal_tsum_of_nonneg (hTermNonneg hx) (hSummableTerm hx)]
  have hMeasTerm (i : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (term i x)) μ :=
    (hContinuous i).measurable.ennreal_ofReal.aemeasurable
  have hMeasOfReal : AEMeasurable (fun x => ENNReal.ofReal (f x)) μ :=
    (AEMeasurable.ennreal_tsum hMeasTerm).congr hOfReal.symm
  have hMeas : AEStronglyMeasurable f μ :=
    hMeasOfReal.ennreal_toReal.aestronglyMeasurable.congr
      (hNonneg.mono fun x hx => ENNReal.toReal_ofReal hx)
  have hTermIntegral (i : ℕ) : (∫ x, term i x ∂μ) = coefficient i := by
    simp only [term, coefficient]
    rw [integral_mul_const]
    change (∫ x in Set.Icc (0 : ℝ) 1, x ^ 2 * (1 - x) ^ (r + i)) * logRatio i = _
    rw [integral_geometric_weight, Nat.cast_add]
    ring
  have hLIntegral :
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ENNReal.ofReal (∑' i, coefficient i) := by
    rw [lintegral_congr_ae hOfReal, lintegral_tsum hMeasTerm]
    have hCast (i : ℕ) : (∫⁻ x, ENNReal.ofReal (term i x) ∂μ) =
        ENNReal.ofReal (coefficient i) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hIntegrableTerm i)
        (hInside.mono fun _ hx => hTermNonneg hx i), hTermIntegral]
    simp_rw [hCast]
    exact (ENNReal.ofReal_tsum_of_nonneg hCoefficientNonneg hCoefficient).symm
  refine ⟨hCoefficient, ⟨hMeas, (hasFiniteIntegral_iff_ofReal hNonneg).mpr ?_⟩, ?_⟩
  · rw [hLIntegral]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hNonneg hMeas, hLIntegral]
    exact ENNReal.toReal_ofReal (tsum_nonneg hCoefficientNonneg)

/-- 深さ `d` の裾確率の基本改善を積分すると `savingDelta d` になる。 -/
private theorem integral_mul_pow_tailDeficitWeight_eq_savingDelta
    (d : ℕ) (hd : 0 < d) :
    (∫ x in Set.Icc (0 : ℝ) 1, x * (1 - x) ^ d * tailDeficitWeight x d) =
      savingDelta d :=
  (integral_mul_pow_tailDeficitWeight_aux d d hd).2.2

end StableMatchingBounds

open Filter Topology

open scoped BigOperators

namespace StableMatchingBounds

/-- 対数の下界から、節約量の差を有理式で下から抑える。 -/
private theorem savingAlpha_lower (d : ℕ) (hd : 0 < d) :
    4 / ((2 * (d : ℝ) + 1) * (d + 1 : ℝ) * (d + 2 : ℝ) * (d + 3 : ℝ)) ≤
      savingAlpha d := by
  let j : ℝ := d
  have hj : 0 < j := Nat.cast_pos.mpr hd
  rw [savingAlpha, savingDelta_sub_succ d hd]
  change 4 / ((2 * j + 1) * (j + 1) * (j + 2) * (j + 3)) ≤
    2 * Real.log ((j + 1) / j) / ((j + 1) * (j + 2) * (j + 3))
  have hRatio : (j + 1) / j = 1 + 1 / j := by
    rw [add_div, div_self hj.ne']
  have hLog := Real.le_log_one_add_of_nonneg (show 0 ≤ 1 / j by positivity)
  have hFraction : 2 * (1 / j) / (1 / j + 2) = 2 / (2 * j + 1) := by
    field_simp
    ring
  rw [hFraction, ← hRatio] at hLog
  calc
    _ = 2 * (2 / (2 * j + 1)) / ((j + 1) * (j + 2) * (j + 3)) := by
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLog (by norm_num)) (by positivity)

/-- 深さ1・2・3での節約量の差を、それぞれ原稿の有理数で下から抑える。 -/
private theorem savingAlpha_lower_bounds :
    (1 / 18 : ℝ) ≤ savingAlpha 1 ∧
      (1 / 75 : ℝ) ≤ savingAlpha 2 ∧
      (1 / 210 : ℝ) ≤ savingAlpha 3 := by
  refine ⟨?_, ?_, ?_⟩
  · convert savingAlpha_lower 1 (by decide) using 1
    norm_num
  · convert savingAlpha_lower 2 (by decide) using 1
    norm_num
  · convert savingAlpha_lower 3 (by decide) using 1
    norm_num

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped BigOperators

namespace StableMatchingBounds

variable {n : ℕ} {smp : SMP n}

/-- 正の深さでの基準節約量は、非負の被積分関数の積分である。 -/
private theorem savingDelta_nonneg_of_pos {k : ℕ} (hk : 0 < k) :
    0 ≤ savingDelta k := by
  rw [← integral_mul_pow_tailDeficitWeight_eq_savingDelta k hk]
  apply setIntegral_nonneg measurableSet_Icc
  intro x hx
  have hWeight : 0 ≤ tailDeficitWeight x k := by
    by_cases h : x ∈ Set.Ioo (0 : ℝ) 1
    · exact (tailDeficitWeight_bounds h hk).1
    · simp [tailDeficitWeight, h]
  exact mul_nonneg (mul_nonneg hx.1 (pow_nonneg (sub_nonneg.mpr hx.2) k)) hWeight

/-- 深さごとの節約は常に非負である。 -/
private theorem supportSizeSaving_nonneg
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    (k : ℕ) (hk : 0 < k) :
    0 ≤ supportSizeSaving D dir m k := by
  have hDelta := savingDelta_nonneg_of_pos hk
  unfold supportSizeSaving
  split_ifs <;> positivity

/-- support が深さより2人以上多ければ、その深さの基準節約量を確保できる。 -/
private theorem savingDelta_le_supportSizeSaving
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    (k : ℕ) (hk : 0 < k)
    (hSize : ((k + 2 : ℕ) : ℕ∞) ≤ Cone.kthSupportSize D dir m k) :
    savingDelta k ≤ supportSizeSaving D dir m k := by
  unfold supportSizeSaving
  split_ifs
  · apply le_mul_of_one_le_left (savingDelta_nonneg_of_pos hk)
    exact le_add_of_nonneg_right (by positivity)
  · exact le_rfl

/-- support が深さより3人以上多いときの節約量。 -/
private theorem supportSizeSaving_eq_of_large_support
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    (k : ℕ) (hSize : ((k + 3 : ℕ) : ℕ∞) ≤ Cone.kthSupportSize D dir m k) :
    supportSizeSaving D dir m k = (1 + (k + 1 : ℝ) / (k + 4 : ℝ)) * savingDelta k := by
  rw [supportSizeSaving, if_pos hSize]

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped BigOperators

open StableMatchingBounds

variable {n : ℕ} {smp : SMP n}


theorem solution
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) :
    basicCredit D dir m + additionalCredit D dir m ≤
      ∑ k ∈ Finset.Icc (1 : ℕ) 4, supportSizeSaving D dir m k := by
  classical
  have hDepths : Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} := by decide
  rw [hDepths]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true]
  have hBasic := basicCredit_le_supportSizeSaving_one_add_two D dir m
  have hThreeNonneg := supportSizeSaving_nonneg D dir m 3 (by decide)
  have hFourNonneg := supportSizeSaving_nonneg D dir m 4 (by decide)
  have hSizeMono := Cone.kthSupportSize_mono D dir m
  by_cases hSimple : IsSelfSufficientSimple D dir m
  · rw [additionalCredit, if_pos hSimple, creditUnit]
    rcases hSimple.2 with hSize | hSize
    · have hThree := savingDelta_le_supportSizeSaving D dir m 3 (by decide) hSize
      have hDelta : savingDelta 4 ≤ savingDelta 3 := by
        have hAlpha := savingAlpha_lower_bounds.2.2
        change (1 / 210 : ℝ) ≤ savingDelta 3 - savingDelta 4 at hAlpha
        linarith
      linarith only [hBasic, hThree, hDelta, hFourNonneg]
    · have hFour := savingDelta_le_supportSizeSaving D dir m 4 (by decide) hSize
      linarith only [hBasic, hFour, hThreeNonneg]
  by_cases hImage : IsSelfSufficientImage D dir m
  · have hNotSimple : ¬ IsSimple D dir m :=
      fun h => (Set.disjoint_left.mp (disjoint_classI_simple D dir)) hImage.1 h
    have hMember : m ∈ classB D dir ∪ classI D dir := Or.inr hImage.1
    have hBasicEq : basicCredit D dir m = savingDelta 1 + savingDelta 2 := by
      simp [basicCredit, hNotSimple, hMember]
    have hSizes : Cone.kthSupportSize D dir m 1 = 3 ∧
        4 ≤ Cone.kthSupportSize D dir m 2 := by
      obtain ⟨a, rfl⟩ := hImage.1
      exact kthSupportSize_imageOfC D dir a
    have hOne := savingDelta_le_supportSizeSaving D dir m 1 (by decide) hSizes.1.ge
    rw [additionalCredit, if_neg hSimple, if_pos hImage, hBasicEq]
    rcases hImage.2 with hSize | hSize
    · have hTwo := supportSizeSaving_eq_of_large_support D dir m 2 hSize
      have hThree := savingDelta_le_supportSizeSaving D dir m 3 (by decide)
        (hSize.trans (hSizeMono (show 2 ≤ 3 by decide)))
      have hCredit := creditBudget_inequalities.1
      norm_num at hTwo
      linarith only [hOne, hTwo, hThree, hFourNonneg, hCredit]
    · have hTwo := savingDelta_le_supportSizeSaving D dir m 2 (by decide) hSizes.2
      have hThree := supportSizeSaving_eq_of_large_support D dir m 3 hSize
      have hFour := savingDelta_le_supportSizeSaving D dir m 4 (by decide)
        (hSize.trans (hSizeMono (show 3 ≤ 4 by decide)))
      have hCredit := creditBudget_inequalities.2.1
      norm_num at hThree
      linarith only [hOne, hTwo, hThree, hFour, hCredit]
  by_cases hStrong : IsStrong D dir m
  · have hNotSimple : ¬ IsSimple D dir m := by
      intro h
      have hSize := hStrong.1
      rw [show Cone.kthSupportSize D dir m 1 = 2 from h] at hSize
      norm_num at hSize
    have hNotMember : m ∉ classB D dir ∪ classI D dir := by
      rintro (hB | ⟨a, rfl⟩)
      · exact hNotSimple hB.1
      · have hSize := hStrong.1
        rw [(kthSupportSize_imageOfC D dir a).1] at hSize
        norm_num at hSize
    have hBasicEq : basicCredit D dir m = savingDelta 1 := by
      simp [basicCredit, hNotSimple, hNotMember]
    have hOne := supportSizeSaving_eq_of_large_support D dir m 1 hStrong.1
    have hTwo := savingDelta_le_supportSizeSaving D dir m 2 (by decide)
      (hStrong.1.trans (hSizeMono (show 1 ≤ 2 by decide)))
    have hCredit := creditBudget_inequalities.2.2.1
    rw [additionalCredit, if_neg hSimple, if_neg hImage, if_pos hStrong, hBasicEq]
    norm_num at hOne
    linarith only [hOne, hTwo, hThreeNonneg, hFourNonneg, hCredit]
  rw [additionalCredit, if_neg hSimple, if_neg hImage, if_neg hStrong]
  linarith only [hBasic, hThreeNonneg, hFourNonneg]
