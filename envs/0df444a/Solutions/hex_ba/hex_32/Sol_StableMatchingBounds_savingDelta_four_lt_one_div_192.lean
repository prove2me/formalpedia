-- Prove2me | solution 1 for StableMatchingBounds.savingDelta_four_lt_one_div_192
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:32:20.46438+00:00
-- url     : https://prove2.me/submissions/6362e315-bf69-4dc4-b723-b08479891c8c

import Mathlib
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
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
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Notation
import Definitions.hex_af.hex_fc.Def_StableMatchingBounds_AdditiveSavings_IntegratedSavings
import Definitions.hex_22.hex_c6.Def_StableMatchingBounds_AdditiveSavings_TailDeficit
import Definitions.hex_91.hex_05.Def_StableMatchingBounds_BasicSavings_Image
import Definitions.hex_d7.hex_dc.Def_StableMatchingBounds_BasicSavings_PartnerPermutation
import Definitions.hex_cf.hex_40.Def_StableMatchingBounds_BasicSavings_Simple
import Definitions.hex_8f.hex_e9.Def_StableMatchingBounds_BasicSavings_ThreePerson
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_bd.hex_75.Def_StableMatchingBounds_ConeCandidates_SupportSize
import Definitions.hex_cc.hex_61.Def_StableMatchingBounds_ConeCandidates_UnrevealedDepth
import Definitions.hex_97.hex_f9.Def_StableMatchingBounds_Cone_Execution
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
import Definitions.hex_18.hex_57.Def_StableMatchingBounds_LocalCharging_Credit
import Definitions.hex_a3.hex_29.Def_StableMatchingBounds_Numerics_CreditBudgets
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
import Theorems.hex_89.hex_d7.Thm_StableMatchingBounds_integral_geometric_weight
import Theorems.hex_c9.hex_78.Thm_StableMatchingBounds_tailDeficitWeight_eq_tsum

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

/-- 正の深さにおける基準節約量の級数は収束する。 -/
private theorem summable_savingDelta_terms (d : ℕ) (hd : 0 < d) :
    Summable (fun i : ℕ =>
      let j : ℝ := (d : ℝ) + (i : ℝ)
      2 * Real.log ((j + 1) / j) / ((j + 1) * (j + 2) * (j + 3))) :=
  (integral_mul_pow_tailDeficitWeight_aux d d hd).1

end StableMatchingBounds

open Filter Topology

open scoped BigOperators

namespace StableMatchingBounds

/-- log (1 + x) の三次近似は、非負の x で上界となる。 -/
private theorem log_one_add_le_cubic {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  let f (y : ℝ) := y - y ^ 2 / 2 + y ^ 3 / 3 - Real.log (1 + y)
  have hDeriv (y : ℝ) (hy : 0 ≤ y) : HasDerivAt f (y ^ 3 / (1 + y)) y := by
    have hLog := ((hasDerivAt_id y).const_add 1).log (show 1 + y ≠ 0 by positivity)
    have hPoly := ((hasDerivAt_id y).sub ((hasDerivAt_pow 2 y).div_const 2)).add
      ((hasDerivAt_pow 3 y).div_const 3)
    convert hPoly.sub hLog using 1 <;> try rfl
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp <;> ring
  have hMono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro y hy
      exact (hDeriv y hy).continuousAt.continuousWithinAt
    · intro y hy
      exact (hDeriv y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' : 0 ≤ y := interior_subset hy
      rw [(hDeriv y hy').deriv]
      positivity
  have hZero : f 0 = 0 := by simp [f]
  have hLe := hMono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  rw [hZero] at hLe
  exact sub_nonneg.mp hLe

/-- 差分が非負で、境界項が零に収束する場合の望遠和。 -/
private theorem hasSum_telescoping {f : ℕ → ℝ} (hLimit : Tendsto f atTop (𝓝 0))
    (hNonneg : ∀ i, 0 ≤ f i - f (i + 1)) :
    HasSum (fun i => f i - f (i + 1)) (f 0) := by
  have hPartial (N : ℕ) : (∑ i ∈ Finset.range N, (f i - f (i + 1))) = f 0 - f N := by
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  apply (hasSum_iff_tendsto_nat_of_nonneg hNonneg _).mpr
  simp_rw [hPartial]
  simpa only [sub_zero] using (tendsto_const_nhds.sub hLimit :
    Tendsto (fun N => f 0 - f N) atTop (𝓝 (f 0 - 0)))

/-- 望遠和の境界項に現れる逆数の極限。 -/
private theorem tendsto_inv_natCast_add (c : ℝ) :
    Tendsto (fun i : ℕ => ((i : ℝ) + c)⁻¹) atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right _ c tendsto_natCast_atTop_atTop).inv_tendsto_atTop

/-- 深さ4からの三次上界の第一項を足した値。 -/
private theorem hasSum_deltaFour_leading :
    HasSum (fun i : ℕ =>
      let j : ℝ := 4 + (i : ℝ)
      2 / (j * (j + 1) * (j + 2) * (j + 3))) (1 / 180 : ℝ) := by
  let remainder (i : ℕ) :=
    let j : ℝ := 4 + (i : ℝ)
    (2 / 3 : ℝ) * j⁻¹ * (j + 1)⁻¹ * (j + 2)⁻¹
  have hLimit : Tendsto remainder atTop (𝓝 0) := by
    have h := (((tendsto_inv_natCast_add 4).const_mul (2 / 3 : ℝ)).mul
      (tendsto_inv_natCast_add 5)).mul (tendsto_inv_natCast_add 6)
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards with i
    simp only [remainder]
    ring_nf
  have hDiff (i : ℕ) : remainder i - remainder (i + 1) =
      let j : ℝ := 4 + (i : ℝ)
      2 / (j * (j + 1) * (j + 2) * (j + 3)) := by
    simp only [remainder, Nat.cast_add, Nat.cast_one]
    field_simp
    ring_nf
  have hSum := hasSum_telescoping hLimit (fun i => by rw [hDiff]; positivity)
  simp_rw [hDiff] at hSum
  convert hSum using 1
  norm_num [remainder]

/-- 深さ5以降の補正項の下界を足した値。 -/
private theorem hasSum_deltaFour_correction_tail :
    HasSum (fun i : ℕ =>
      let j : ℝ := 5 + (i : ℝ)
      1 / (j * (j + 1) * (j + 2) * (j + 3) * (j + 4))) (1 / 6720 : ℝ) := by
  let remainder (i : ℕ) :=
    let j : ℝ := 5 + (i : ℝ)
    (1 / 4 : ℝ) * j⁻¹ * (j + 1)⁻¹ * (j + 2)⁻¹ * (j + 3)⁻¹
  have hLimit : Tendsto remainder atTop (𝓝 0) := by
    have h := ((((tendsto_inv_natCast_add 5).const_mul (1 / 4 : ℝ)).mul
      (tendsto_inv_natCast_add 6)).mul (tendsto_inv_natCast_add 7)).mul
        (tendsto_inv_natCast_add 8)
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards with i
    simp only [remainder]
    ring_nf
  have hDiff (i : ℕ) : remainder i - remainder (i + 1) =
      let j : ℝ := 5 + (i : ℝ)
      1 / (j * (j + 1) * (j + 2) * (j + 3) * (j + 4)) := by
    simp only [remainder, Nat.cast_add, Nat.cast_one]
    field_simp
    ring_nf
  have hSum := hasSum_telescoping hLimit (fun i => by rw [hDiff]; positivity)
  simp_rw [hDiff] at hSum
  convert hSum using 1
  norm_num [remainder]

end StableMatchingBounds

open Filter Topology

open scoped BigOperators

open StableMatchingBounds


theorem solution :
    savingDelta 4 < (1 / 192 : ℝ) := by
  let leading (i : ℕ) :=
    let j : ℝ := 4 + (i : ℝ)
    2 / (j * (j + 1) * (j + 2) * (j + 3))
  let correction : ℕ → ℝ
    | 0 => 1 / 3360
    | i + 1 =>
        let j : ℝ := 5 + (i : ℝ)
        1 / (j * (j + 1) * (j + 2) * (j + 3) * (j + 4))
  let term (i : ℕ) :=
    let j : ℝ := 4 + (i : ℝ)
    2 * Real.log ((j + 1) / j) / ((j + 1) * (j + 2) * (j + 3))
  have hLeading : HasSum leading (1 / 180 : ℝ) := hasSum_deltaFour_leading
  have hTail : HasSum (fun i => correction (i + 1)) (1 / 6720 : ℝ) :=
    hasSum_deltaFour_correction_tail
  have hCorrection : Summable correction := (summable_nat_add_iff 1).mp hTail.summable
  have hCorrectionSum : (∑' i, correction i) = (1 / 3360 + 1 / 6720 : ℝ) := by
    rw [hCorrection.tsum_eq_zero_add, hTail.tsum_eq]
  have hCorrectionLe (i : ℕ) :
      correction i ≤
        let j : ℝ := 4 + (i : ℝ)
        1 / (j ^ 2 * (j + 1) * (j + 2) * (j + 3)) := by
    cases i with
    | zero => norm_num [correction]
    | succ i =>
        let j : ℝ := 5 + (i : ℝ)
        have hj : 0 < j := by dsimp [j]; positivity
        have hIndex : 4 + (i.succ : ℝ) = j := by
          simp only [j, Nat.cast_succ]
          ring
        dsimp only
        rw [hIndex]
        change 1 / (j * (j + 1) * (j + 2) * (j + 3) * (j + 4)) ≤
          1 / (j ^ 2 * (j + 1) * (j + 2) * (j + 3))
        apply one_div_le_one_div_of_le (by positivity)
        have hFactor : j * j ≤ j * (j + 4) :=
          mul_le_mul_of_nonneg_left (by linarith) hj.le
        calc
          _ = (j * j) * ((j + 1) * (j + 2) * (j + 3)) := by ring
          _ ≤ (j * (j + 4)) * ((j + 1) * (j + 2) * (j + 3)) :=
            mul_le_mul_of_nonneg_right hFactor (by positivity)
          _ = _ := by ring
  have hTerm (i : ℕ) : term i ≤ leading i - (5 / 6 : ℝ) * correction i := by
    let j : ℝ := 4 + (i : ℝ)
    have hj : 0 < j := by dsimp [j]; positivity
    have hFour : 4 ≤ j := le_add_of_nonneg_right (Nat.cast_nonneg i)
    have hInv : 1 / j ≤ (1 / 4 : ℝ) := one_div_le_one_div_of_le (by norm_num) hFour
    have hLog : Real.log (1 + 1 / j) ≤ 1 / j - (5 / 12 : ℝ) * (1 / j) ^ 2 := by
      apply (log_one_add_le_cubic (by positivity)).trans
      have hCube := mul_le_mul_of_nonneg_right hInv (sq_nonneg (1 / j))
      nlinarith only [hCube]
    have hRatio : (j + 1) / j = 1 + 1 / j := by rw [add_div, div_self hj.ne']
    change 2 * Real.log ((j + 1) / j) / ((j + 1) * (j + 2) * (j + 3)) ≤
      2 / (j * (j + 1) * (j + 2) * (j + 3)) - (5 / 6 : ℝ) * correction i
    rw [hRatio]
    calc
      _ ≤ 2 * (1 / j - (5 / 12 : ℝ) * (1 / j) ^ 2) / ((j + 1) * (j + 2) * (j + 3)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLog (by norm_num)) (by positivity)
      _ = 2 / (j * (j + 1) * (j + 2) * (j + 3)) -
          (5 / 6 : ℝ) * (1 / (j ^ 2 * (j + 1) * (j + 2) * (j + 3))) := by
        field_simp
        ring_nf
      _ ≤ _ := sub_le_sub_left
        (mul_le_mul_of_nonneg_left (hCorrectionLe i) (by norm_num)) _
  have hSummable : Summable term := summable_savingDelta_terms 4 (by decide)
  have hBound := hSummable.tsum_le_tsum hTerm
    (hLeading.summable.sub (hCorrection.mul_left (5 / 6 : ℝ)))
  rw [hLeading.summable.tsum_sub (hCorrection.mul_left (5 / 6 : ℝ)),
    hLeading.tsum_eq, tsum_mul_left, hCorrectionSum] at hBound
  change (∑' i, term i) < (1 / 192 : ℝ)
  exact hBound.trans_lt (by norm_num)
