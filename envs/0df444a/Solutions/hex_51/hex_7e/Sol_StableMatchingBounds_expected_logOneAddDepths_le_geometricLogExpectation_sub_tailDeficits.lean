-- Prove2me | solution 1 for StableMatchingBounds.expected_logOneAddDepths_le_geometricLogExpectation_sub_tailDeficits
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:22:17.888607+00:00
-- url     : https://prove2.me/submissions/93a14698-605f-4da5-9098-9d95f99e0466

import Mathlib
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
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
import Definitions.hex_22.hex_c6.Def_StableMatchingBounds_AdditiveSavings_TailDeficit
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_bd.hex_75.Def_StableMatchingBounds_ConeCandidates_SupportSize
import Definitions.hex_cc.hex_61.Def_StableMatchingBounds_ConeCandidates_UnrevealedDepth
import Definitions.hex_97.hex_f9.Def_StableMatchingBounds_Cone_Execution
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
import Definitions.hex_b6.hex_61.Def_StableMatchingBounds_GeometricBenchmark_WitnessSeparation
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
import Theorems.hex_1d.hex_0c.Thm_StableMatchingBounds_expected_logOneAddDepths_le_independent
import Theorems.hex_eb.hex_00.Thm_StableMatchingBounds_geometricMeasure_Ici
import Theorems.hex_b6.hex_b4.Thm_StableMatchingBounds_lintegral_eq_tsum_nat_tail
import Theorems.hex_fd.hex_4d.Thm_StableMatchingBounds_measurable_maxUnrevealedDepth
import Theorems.hex_1b.hex_d6.Thm_StableMatchingBounds_measure_maxUnrevealedDepth_ge_withFixed
import Theorems.hex_46.hex_4c.Thm_StableMatchingBounds_summable_weightedTailDeficits

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace StableMatchingBounds

/-- 裾確率の不足分は非負であり、幾何分布の裾確率以下である。 -/
private theorem tailProbabilityDeficit_bounds {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 0 < k) :
    0 ≤ tailProbabilityDeficit D dir m x k ∧
      tailProbabilityDeficit D dir m x k ≤ (1 - x) ^ k := by
  unfold tailProbabilityDeficit
  refine ⟨sub_nonneg.mpr ?_, sub_le_self _ ENNReal.toReal_nonneg⟩
  have hBase : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
  have hTail := (measure_maxUnrevealedDepth_ge_withFixed D dir m x hx k hk).2
  rw [← ENNReal.ofReal_pow hBase] at hTail
  simpa only [ENNReal.toReal_ofReal (pow_nonneg hBase k)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hTail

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

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace StableMatchingBounds

/-- 裾和公式を、収束する実数値級数の等式に移す。 -/
private theorem integral_eq_add_tsum_nat_tail
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (f : ℕ → ℝ) (hf : Monotone f) (h0 : 0 ≤ f 0) (hInt : Integrable f μ) :
    let term (k : ℕ) := μ.real (Set.Ici (k + 1)) * (f (k + 1) - f k)
    Summable term ∧ μ[f] = f 0 + ∑' k, term k := by
  let term (k : ℕ) := μ.real (Set.Ici (k + 1)) * (f (k + 1) - f k)
  let mass (k : ℕ) := ENNReal.ofReal (f (k + 1) - f k) * μ (Set.Ici (k + 1))
  have hJump (k : ℕ) : 0 ≤ f (k + 1) - f k := sub_nonneg.mpr (hf (Nat.le_succ k))
  have hNonneg : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall fun k => h0.trans (hf (Nat.zero_le k))
  have hSum : ENNReal.ofReal (μ[f]) = ENNReal.ofReal (f 0) + ∑' k, mass k :=
    (ofReal_integral_eq_lintegral_ofReal hInt hNonneg).trans (lintegral_eq_tsum_nat_tail μ f hf h0)
  have hFinite : (∑' k, mass k) ≠ ⊤ := by
    intro h
    rw [h, add_top] at hSum
    exact ENNReal.ofReal_ne_top hSum
  have hMassFinite (k : ℕ) : mass k ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hReal (k : ℕ) : (mass k).toReal = term k := by
    simp only [mass, term, Measure.real_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hJump k)]
    exact mul_comm _ _
  have hCoe (k : ℕ) : (↑(mass k).toNNReal : ℝ≥0∞) = mass k :=
    ENNReal.coe_toNNReal (hMassFinite k)
  have hTerm : Summable term := by
    apply (ENNReal.tsum_coe_ne_top_iff_summable_coe.mp ?_).congr hReal
    simpa only [hCoe] using hFinite
  have hIntegralNonneg : 0 ≤ μ[f] := integral_nonneg fun k => h0.trans (hf (Nat.zero_le k))
  have h := congrArg ENNReal.toReal hSum
  rw [ENNReal.toReal_ofReal hIntegralNonneg, ENNReal.toReal_add ENNReal.ofReal_ne_top hFinite,
    ENNReal.toReal_ofReal h0, ENNReal.tsum_toReal_eq hMassFinite] at h
  simp_rw [hReal] at h
  exact ⟨hTerm, h⟩

/-- 二つの分布での単調関数の期待値の差を、裾確率の差の級数で表す。 -/
private theorem integral_sub_eq_tsum_nat_tail_sub
    (μ ν : Measure ℕ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : ℕ → ℝ) (hf : Monotone f) (h0 : 0 ≤ f 0)
    (hμ : Integrable f μ) (hν : Integrable f ν) :
    ν[f] - μ[f] =
      ∑' k : ℕ, (ν.real (Set.Ici (k + 1)) - μ.real (Set.Ici (k + 1))) *
        (f (k + 1) - f k) := by
  obtain ⟨hTermμ, hEqμ⟩ := integral_eq_add_tsum_nat_tail μ f hf h0 hμ
  obtain ⟨hTermν, hEqν⟩ := integral_eq_add_tsum_nat_tail ν f hf h0 hν
  simp only [sub_mul]
  rw [hTermν.tsum_sub hTermμ, hEqν, hEqμ]
  ring

/-- 裾確率が幾何分布以下なら、対数の増分の期待値は重み以上である。 -/
private theorem tailDeficitWeight_le_integral_logRatio_of_tail_le
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 0 < k)
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hTail : ∀ j : ℕ, ν (Set.Ici (j + 1)) ≤
      geometricMeasure ⟨x, hx.1.le, hx.2.le⟩ (Set.Ici (j + 1))) :
    tailDeficitWeight x k ≤
      ν[fun g : ℕ => Real.log (((g : ℝ) + k + 1) / ((g : ℝ) + k))] := by
  let γ := geometricMeasure ⟨x, hx.1.le, hx.2.le⟩
  letI : IsProbabilityMeasure γ := inferInstance
  let ratio (g : ℕ) := ((g : ℝ) + k + 1) / ((g : ℝ) + k)
  let logRatio (g : ℕ) := Real.log (ratio g)
  let complement (g : ℕ) := Real.log 2 - logRatio g
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hDenom (g : ℕ) : 0 < (g : ℝ) + k := by positivity
  have hRewrite (g : ℕ) : ratio g = 1 + 1 / ((g : ℝ) + k) := by
    dsimp only [ratio]
    rw [add_div, div_self (hDenom g).ne']
  have hRatioGe (g : ℕ) : 1 ≤ ratio g := by
    rw [hRewrite]
    exact le_add_of_nonneg_right (by positivity)
  have hLogBounds (g : ℕ) : 0 ≤ logRatio g ∧ logRatio g ≤ Real.log 2 := by
    refine ⟨Real.log_nonneg (hRatioGe g), Real.log_le_log (zero_lt_one.trans_le (hRatioGe g)) ?_⟩
    rw [hRewrite]
    have hg : 0 ≤ (g : ℝ) := Nat.cast_nonneg g
    linarith [(div_le_one (hDenom g)).mpr (show 1 ≤ (g : ℝ) + k by linarith)]
  have hMono : Monotone complement := by
    intro a b hab
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    apply sub_le_sub_left
    apply Real.log_le_log (zero_lt_one.trans_le (hRatioGe b))
    rw [hRewrite, hRewrite]
    have hDenomLe : (a : ℝ) + k ≤ (b : ℝ) + k := by linarith
    exact add_le_add_right (one_div_le_one_div_of_le (hDenom a) hDenomLe) 1
  have hLogInt (ρ : Measure ℕ) [IsProbabilityMeasure ρ] : Integrable logRatio ρ := by
    have hMeas : Measurable logRatio := Measurable.of_discrete
    apply (integrable_const (Real.log 2)).mono' hMeas.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun g => by
      simpa only [Real.norm_of_nonneg (hLogBounds g).1] using (hLogBounds g).2
  have hCompInt (ρ : Measure ℕ) [IsProbabilityMeasure ρ] : Integrable complement ρ :=
    (integrable_const (Real.log 2)).sub (hLogInt ρ)
  have hCompEq (ρ : Measure ℕ) [IsProbabilityMeasure ρ] :
      ρ[complement] = Real.log 2 - ρ[logRatio] := by
    change (∫ g, Real.log 2 - logRatio g ∂ρ) = _
    rw [integral_sub (integrable_const _) (hLogInt ρ)]
    simp [Measure.real_def]
  have hDiff := integral_sub_eq_tsum_nat_tail_sub ν γ complement hMono
    (sub_nonneg.mpr (hLogBounds 0).2) (hCompInt ν) (hCompInt γ)
  have hNonneg : 0 ≤ γ[complement] - ν[complement] := by
    rw [hDiff]
    apply tsum_nonneg
    intro j
    apply mul_nonneg
    · exact sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top γ _) (hTail j))
    · exact sub_nonneg.mpr (hMono (Nat.le_succ j))
  rw [hCompEq γ, hCompEq ν] at hNonneg
  rw [tailDeficitWeight, dif_pos hx]
  change γ[logRatio] ≤ ν[logRatio]
  linarith

/-- 幾何分布で裾を抑えられる自然数値変数は、有限の平均を持つ。 -/
private theorem integrable_natCast_of_geometric_tail
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hTail : ∀ k : ℕ, μ (Set.Ici (k + 1)) ≤
      geometricMeasure ⟨x, hx.1.le, hx.2.le⟩ (Set.Ici (k + 1))) :
    Integrable (fun k : ℕ => (k : ℝ)) μ := by
  have hMeas : Measurable (fun k : ℕ => (k : ℝ)) := Measurable.of_discrete
  have hNonneg : 0 ≤ᵐ[μ] (fun k : ℕ => (k : ℝ)) :=
    Filter.Eventually.of_forall fun k => Nat.cast_nonneg k
  refine ⟨hMeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hNonneg).mpr ?_⟩
  have hMono : Monotone (fun k : ℕ => (k : ℝ)) := fun _ _ h => Nat.cast_le.mpr h
  rw [lintegral_eq_tsum_nat_tail μ _ hMono (by simp)]
  simp only [Nat.cast_zero, ENNReal.ofReal_zero, zero_add, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_left, ENNReal.ofReal_one, one_mul]
  have hy : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
  have hy' : 1 - x < 1 := by linarith [hx.1]
  have hSum := (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hy hy')
  have hMajor : (∑' k : ℕ, μ (Set.Ici (k + 1))) ≤
      ∑' k : ℕ, ENNReal.ofReal ((1 - x) ^ (k + 1)) :=
    ENNReal.tsum_le_tsum (fun k => (hTail k).trans_eq (geometricMeasure_Ici hx (k + 1)))
  exact hMajor.trans_lt hSum.tsum_ofReal_lt_top

/-- 有限な平均を持つ二つの自然数値変数について、対数和は可積分である。 -/
private theorem integrable_logSum_prod
    (μ ν : Measure ℕ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun k : ℕ => (k : ℝ)) μ)
    (hν : Integrable (fun k : ℕ => (k : ℝ)) ν) :
    Integrable (fun z : ℕ × ℕ => Real.log (1 + (z.1 : ℝ) + (z.2 : ℝ))) (μ.prod ν) := by
  have hLeft : Integrable (fun z : ℕ × ℕ => (z.1 : ℝ)) (μ.prod ν) :=
    (measurePreserving_fst (μ := μ) (ν := ν)).integrable_comp hμ.aestronglyMeasurable |>.mpr hμ
  have hRight : Integrable (fun z : ℕ × ℕ => (z.2 : ℝ)) (μ.prod ν) :=
    (measurePreserving_snd (μ := μ) (ν := ν)).integrable_comp hν.aestronglyMeasurable |>.mpr hν
  have hMeas : Measurable (fun z : ℕ × ℕ => Real.log (1 + (z.1 : ℝ) + (z.2 : ℝ))) :=
    Measurable.of_discrete
  apply (hLeft.add hRight).mono' hMeas.aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_of_nonneg (Real.log_nonneg (by
    have h₁ := Nat.cast_nonneg (α := ℝ) z.1
    have h₂ := Nat.cast_nonneg (α := ℝ) z.2
    linarith))]
  have hLog := Real.log_le_sub_one_of_pos
    (show 0 < 1 + (z.1 : ℝ) + (z.2 : ℝ) by positivity)
  change Real.log (1 + (z.1 : ℝ) + (z.2 : ℝ)) ≤ (z.1 : ℝ) + (z.2 : ℝ)
  linarith

/-- 独立な一方の深度を幾何分布に置き換えたときの期待値の増加を下から抑える。 -/
private theorem weightedDeficit_le_integral_prod_sub
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (μ ν : Measure ℕ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ k : ℕ, μ (Set.Ici (k + 1)) ≤
      geometricMeasure ⟨x, hx.1.le, hx.2.le⟩ (Set.Ici (k + 1)))
    (hν : ∀ k : ℕ, ν (Set.Ici (k + 1)) ≤
      geometricMeasure ⟨x, hx.1.le, hx.2.le⟩ (Set.Ici (k + 1))) :
    let γ := geometricMeasure ⟨x, hx.1.le, hx.2.le⟩
    let score (z : ℕ × ℕ) := Real.log (1 + (z.1 : ℝ) + (z.2 : ℝ))
    (∑' k : ℕ, (γ.real (Set.Ici (k + 1)) - μ.real (Set.Ici (k + 1))) *
      tailDeficitWeight x (k + 1)) ≤ (γ.prod ν)[score] - (μ.prod ν)[score] := by
  let γ := geometricMeasure ⟨x, hx.1.le, hx.2.le⟩
  letI : IsProbabilityMeasure γ := inferInstance
  let score (z : ℕ × ℕ) := Real.log (1 + (z.1 : ℝ) + (z.2 : ℝ))
  let f (a : ℕ) := ν[fun b : ℕ => score (a, b)]
  let deficit (k : ℕ) := γ.real (Set.Ici (k + 1)) - μ.real (Set.Ici (k + 1))
  have hMeanμ := integrable_natCast_of_geometric_tail hx μ hμ
  have hMeanν := integrable_natCast_of_geometric_tail hx ν hν
  have hMeanγ := integrable_natCast_of_geometric_tail hx γ (fun _ => le_rfl)
  have hIntμ : Integrable score (μ.prod ν) := integrable_logSum_prod μ ν hMeanμ hMeanν
  have hIntγ : Integrable score (γ.prod ν) := integrable_logSum_prod γ ν hMeanγ hMeanν
  have hSlice (a : ℕ) : Integrable (fun b => score (a, b)) ν := by
    have hMeas : Measurable (fun b => score (a, b)) := Measurable.of_discrete
    apply ((integrable_const (a : ℝ)).add hMeanν).mono' hMeas.aestronglyMeasurable
    filter_upwards with b
    change ‖Real.log (1 + (a : ℝ) + (b : ℝ))‖ ≤ (a : ℝ) + (b : ℝ)
    have ha := Nat.cast_nonneg (α := ℝ) a
    have hb := Nat.cast_nonneg (α := ℝ) b
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + (a : ℝ) + (b : ℝ) by positivity)]
  have hMono : Monotone f := by
    intro a b hab
    apply integral_mono (hSlice a) (hSlice b)
    intro z
    have h := Nat.cast_le (α := ℝ).mpr hab
    exact Real.log_le_log (by positivity) (by linarith)
  have h0 : 0 ≤ f 0 := by
    apply integral_nonneg
    intro b
    apply Real.log_nonneg
    change 1 ≤ 1 + ((0 : ℕ) : ℝ) + (b : ℝ)
    simp only [Nat.cast_zero, add_zero]
    exact le_add_of_nonneg_right (Nat.cast_nonneg b)
  have hJump (k : ℕ) : f (k + 1) - f k =
      ν[fun g : ℕ => Real.log (((g : ℝ) + (k + 1 : ℕ) + 1) / ((g : ℝ) + (k + 1 : ℕ)))] := by
    change (∫ b, score (k + 1, b) ∂ν) - (∫ b, score (k, b) ∂ν) = _
    rw [← integral_sub (hSlice (k + 1)) (hSlice k)]
    apply integral_congr_ae
    filter_upwards with g
    simp only [score, Nat.cast_add, Nat.cast_one]
    rw [← Real.log_div (by positivity) (by positivity)]
    have hNum : 1 + ((k : ℝ) + 1) + g = (g : ℝ) + ((k : ℝ) + 1) + 1 := by ring
    have hDen : 1 + (k : ℝ) + g = (g : ℝ) + ((k : ℝ) + 1) := by ring
    rw [hNum, hDen]
  have hDeficit (k : ℕ) : 0 ≤ deficit k :=
    sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top γ _) (hμ k))
  have hSumDiff : Summable (fun k => deficit k * (f (k + 1) - f k)) := by
    obtain ⟨hTermγ, _⟩ := integral_eq_add_tsum_nat_tail γ f hMono h0 hIntγ.integral_prod_left
    obtain ⟨hTermμ, _⟩ := integral_eq_add_tsum_nat_tail μ f hMono h0 hIntμ.integral_prod_left
    exact (hTermγ.sub hTermμ).congr (fun k => (sub_mul _ _ _).symm)
  have hBound (k : ℕ) :
      deficit k * tailDeficitWeight x (k + 1) ≤ deficit k * (f (k + 1) - f k) := by
    rw [hJump k]
    exact mul_le_mul_of_nonneg_left
      (tailDeficitWeight_le_integral_logRatio_of_tail_le hx (Nat.zero_lt_succ k) ν hν)
      (hDeficit k)
  have hSummable : Summable (fun k => deficit k * tailDeficitWeight x (k + 1)) :=
    hSumDiff.of_nonneg_of_le (fun k =>
      mul_nonneg (hDeficit k) (tailDeficitWeight_bounds hx (Nat.zero_lt_succ k)).1) hBound
  change (∑' k, deficit k * tailDeficitWeight x (k + 1)) ≤ (γ.prod ν)[score] - (μ.prod ν)[score]
  rw [integral_prod score hIntγ, integral_prod score hIntμ]
  change (∑' k, deficit k * tailDeficitWeight x (k + 1)) ≤ γ[f] - μ[f]
  rw [integral_sub_eq_tsum_nat_tail_sub μ γ f hMono h0
    hIntμ.integral_prod_left hIntγ.integral_prod_left]
  exact Summable.tsum_le_tsum hBound hSummable hSumDiff

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped ENNReal

open StableMatchingBounds


theorem solution
    {n : ℕ} {smp : SMP n} (D : LowerSet (Rotation smp)) (m : smp.Man)
    (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (revealPriorityMeasureWithFixed m x)[fun U =>
      Cone.logOneAddDepths D U U m] ≤
      geometricLogExpectation x -
        ∑' k : ℕ, (tailProbabilityDeficit D .backward m x (k + 1) +
          tailProbabilityDeficit D .forward m x (k + 1)) *
            tailDeficitWeight x (k + 1) := by
  let μ := revealPriorityMeasureWithFixed m x
  let γ := geometricMeasure ⟨x, hx.1.le, hx.2.le⟩
  let depth (dir : OutwardDirection) (U : RevealPriority smp) :=
    Cone.maxUnrevealedDepth D dir U m
  let law (dir : OutwardDirection) := μ.map (depth dir)
  let score (z : ℕ × ℕ) := Real.log (1 + (z.1 : ℝ) + (z.2 : ℝ))
  let weighted (dir : OutwardDirection) (k : ℕ) :=
    tailProbabilityDeficit D dir m x (k + 1) * tailDeficitWeight x (k + 1)
  have hDepthMeas (dir : OutwardDirection) : Measurable (depth dir) :=
    measurable_maxUnrevealedDepth D dir m
  letI : IsProbabilityMeasure γ := inferInstance
  letI (dir : OutwardDirection) : IsProbabilityMeasure (law dir) := by
    constructor
    change (μ.map (depth dir)) Set.univ = 1
    rw [Measure.map_apply (hDepthMeas dir) MeasurableSet.univ]
    simp
  have hHy : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
  have hTail (dir : OutwardDirection) (k : ℕ) :
      (law dir) (Set.Ici (k + 1)) ≤ γ (Set.Ici (k + 1)) := by
    change (μ.map (depth dir)) (Set.Ici (k + 1)) ≤ geometricMeasure ⟨x, hx.1.le, hx.2.le⟩ (Set.Ici (k + 1))
    rw [Measure.map_apply (hDepthMeas dir) measurableSet_Ici, geometricMeasure_Ici hx,
      ENNReal.ofReal_pow hHy]
    exact (measure_maxUnrevealedDepth_ge_withFixed D dir m x hx (k + 1) (Nat.zero_lt_succ k)).2
  have hDeficit (dir : OutwardDirection) (k : ℕ) :
      γ.real (Set.Ici (k + 1)) - (law dir).real (Set.Ici (k + 1)) =
        tailProbabilityDeficit D dir m x (k + 1) := by
    simp only [Measure.real_def, law, tailProbabilityDeficit, γ, geometricMeasure_Ici hx,
      ENNReal.toReal_ofReal (pow_nonneg hHy _)]
    rw [Measure.map_apply (hDepthMeas dir) measurableSet_Ici]
    rfl
  have hSum : (∑' k : ℕ, (tailProbabilityDeficit D .backward m x (k + 1) +
      tailProbabilityDeficit D .forward m x (k + 1)) * tailDeficitWeight x (k + 1)) =
      (∑' k, weighted .backward k) + ∑' k, weighted .forward k := by
    have hBoth : Summable (fun k => weighted .backward k + weighted .forward k) :=
      (summable_weightedTailDeficits D m x hx).congr (fun _ => add_mul _ _ _)
    have hSign (dir : OutwardDirection) (k : ℕ) : 0 ≤ weighted dir k :=
      mul_nonneg (tailProbabilityDeficit_bounds D dir m hx (Nat.zero_lt_succ k)).1
        (tailDeficitWeight_bounds hx (Nat.zero_lt_succ k)).1
    have hLeft : Summable (weighted .backward) :=
      hBoth.of_nonneg_of_le (hSign .backward)
        (fun k => le_add_of_nonneg_right (hSign .forward k))
    have hRight : Summable (weighted .forward) :=
      hBoth.of_nonneg_of_le (hSign .forward)
        (fun k => le_add_of_nonneg_left (hSign .backward k))
    rw [← hLeft.tsum_add hRight]
    exact tsum_congr (fun _ => add_mul _ _ _)
  -- 先に後退の分布を置き換える。
  have hLeft : (∑' k, weighted .backward k) ≤
      (γ.prod (law .forward))[score] - ((law .backward).prod (law .forward))[score] := by
    have h := weightedDeficit_le_integral_prod_sub hx (law .backward) (law .forward)
      (hTail .backward) (hTail .forward)
    change (∑' k, (γ.real (Set.Ici (k + 1)) - (law .backward).real (Set.Ici (k + 1))) *
      tailDeficitWeight x (k + 1)) ≤
      (γ.prod (law .forward))[score] - ((law .backward).prod (law .forward))[score] at h
    simpa only [hDeficit, weighted] using h
  have hSwap : ((law .forward).prod γ)[score] = (γ.prod (law .forward))[score] := by
    rw [← integral_prod_swap (μ := law .forward) (ν := γ) score]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun g => by
      change Real.log (1 + (g.2 : ℝ) + (g.1 : ℝ)) =
        Real.log (1 + (g.1 : ℝ) + (g.2 : ℝ))
      congr 1
      ring
  -- 対数和は対称なので、前進の分布にも同じ評価を使える。
  have hRight : (∑' k, weighted .forward k) ≤ (γ.prod γ)[score] - (γ.prod (law .forward))[score] := by
    have h := weightedDeficit_le_integral_prod_sub hx (law .forward) γ (hTail .forward)
      (fun _ => le_rfl)
    change (∑' k, (γ.real (Set.Ici (k + 1)) - (law .forward).real (Set.Ici (k + 1))) *
      tailDeficitWeight x (k + 1)) ≤ (γ.prod γ)[score] - ((law .forward).prod γ)[score] at h
    simpa only [hDeficit, weighted, hSwap] using h
  let depths := Prod.map (depth .backward) (depth .forward)
  have hDepthsMeas : Measurable depths := (hDepthMeas .backward).prodMap (hDepthMeas .forward)
  have hDepthsLaw : (μ.prod μ).map depths = (law .backward).prod (law .forward) :=
    (Measure.map_prod_map μ μ (hDepthMeas .backward) (hDepthMeas .forward)).symm
  have hScoreMeas : Measurable score := Measurable.of_discrete
  have hIndependent :
      (μ.prod μ)[fun uv : RevealPriority smp × RevealPriority smp =>
        Cone.logOneAddDepths D uv.1 uv.2 m] = ((law .backward).prod (law .forward))[score] := by
    rw [← hDepthsLaw]
    exact (integral_map hDepthsMeas.aemeasurable hScoreMeas.aestronglyMeasurable).symm
  have hBound : ((law .backward).prod (law .forward))[score] ≤ (γ.prod γ)[score] -
      ((∑' k, weighted .backward k) + ∑' k, weighted .forward k) := by
    linarith
  rw [geometricLogExpectation, dif_pos hx, hSum]
  apply (expected_logOneAddDepths_le_independent D m x).trans
  rw [hIndependent]
  exact hBound
