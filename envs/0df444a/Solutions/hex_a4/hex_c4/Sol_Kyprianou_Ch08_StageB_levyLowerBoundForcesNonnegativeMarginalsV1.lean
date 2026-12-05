-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.levyLowerBoundForcesNonnegativeMarginalsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:55:37.734358+00:00
-- url     : https://prove2.me/submissions/5626e1b8-92ca-4539-9a84-6d0b6350d9e3

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P) (C : ℝ)
    (hbound : ∀ t, ∀ᵐ ω ∂P, C ≤ X t ω) :
    ∀ t, ∀ᵐ ω ∂P, 0 ≤ X t ω := by
  intro t
  have hzero : ∀ j : ℕ, P {ω | X t ω < -(1 / ((j : ℝ) + 1))} = 0 := by
    intro j
    let ε : ℝ := 1 / ((j : ℝ)+1)
    have he : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨n,hn⟩ := exists_nat_gt (-C / ε)
    have hn' : (n : ℝ) * -ε < C := by
      have hh := (div_lt_iff₀ he).1 hn
      linarith
    let T : Fin (n+1) → ℝ≥0 := fun i => (i.val : ℝ≥0) * t
    have hT : Monotone T := fun i k hik => mul_le_mul_of_nonneg_right (by exact_mod_cast hik) (by positivity)
    let A : Set Ω := ⋂ i : Fin n, increment X (T i.castSucc) (T i.succ) ⁻¹' Iio (-ε)
    have hsubset : A ⊆ {ω | X ((n : ℝ≥0) * t) ω < C} := by
      intro ω hω
      have hinc : ∀ i : Fin n,
          X (((i.val + 1 : ℕ) : ℝ≥0) * t) ω - X ((i.val : ℝ≥0) * t) ω < -ε := by
        intro i
        simpa only [A, mem_iInter, T, Fin.val_succ, Fin.val_castSucc, mem_preimage, mem_Iio,
          increment] using (mem_iInter.mp hω) i
      have hle : (∑ i : Fin n,
          (X (((i.val + 1 : ℕ) : ℝ≥0) * t) ω - X ((i.val : ℝ≥0) * t) ω)) ≤
          (∑ _i : Fin n, -ε) :=
        Finset.sum_le_sum fun i _ => (hinc i).le
      rw [Fin.sum_univ_eq_sum_range
        (fun k : ℕ => X (((k+1 : ℕ) : ℝ≥0) * t) ω - X ((k : ℝ≥0) * t) ω),
        Finset.sum_range_sub (fun k : ℕ => X ((k : ℝ≥0) * t) ω)] at hle
      have h0 : X 0 ω = 0 := congrFun hX.start_zero ω
      have hnc : X ((n : ℝ≥0) * t) ω ≤ (n : ℝ) * -ε := by
        simpa [h0, nsmul_eq_mul] using hle
      exact hnc.trans_lt hn'
    have hm0 : P A = 0 := measure_mono_null hsubset <| by
      have h := ae_iff.mp (hbound ((n : ℝ≥0)*t))
      simpa only [not_le] using h
    have hI := (hX.indep_increments n T hT).measure_inter_preimage_eq_mul
      Finset.univ (sets := fun _ => Iio (-ε)) (fun _ _ => measurableSet_Iio)
    have hm (i : Fin n) : P (increment X (T i.castSucc) (T i.succ) ⁻¹' Iio (-ε)) =
        P {ω | X t ω < -ε} := by
      have heq : T i.succ = T i.castSucc + t := by simp [T, add_mul]
      rw [heq, (hX.stationary_increments (T i.castSucc) t).measure_preimage_eq measurableSet_Iio]
      have hz : X 0 = fun _ => 0 := hX.start_zero
      change P {ω | X t ω - X 0 ω < -ε} = P {ω | X t ω < -ε}
      simp only [hz, sub_zero]
    simp only [Finset.mem_univ, iInter_true] at hI
    change P A = _ at hI
    rw [hm0] at hI
    simp_rw [hm] at hI
    by_contra hpos
    have hp : (∏ _i : Fin n, P {ω | X t ω < -ε}) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun _ _ => hpos)
    exact hp hI.symm
  have hAE (j : ℕ) : ∀ᵐ ω ∂P, -(1 / ((j : ℝ)+1)) ≤ X t ω := by
    apply ae_iff.mpr
    simpa only [not_le] using hzero j
  filter_upwards [ae_all_iff.mpr hAE] with ω hω
  have hlim : Tendsto (fun j : ℕ => -(1 / ((j : ℝ)+1))) atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  exact le_of_tendsto hlim (Eventually.of_forall hω)
