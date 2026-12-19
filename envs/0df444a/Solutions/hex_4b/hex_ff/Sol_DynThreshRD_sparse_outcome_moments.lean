-- Prove2me | solution 1 for DynThreshRD.sparse_outcome_moments
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:13:46.823017+00:00
-- url     : https://prove2.me/submissions/bf245d26-b4a5-4c10-98e6-72ad4ba75514

import Theorems.hex_47.hex_c4.Thm_DynThreshRD_sparse_moment_bounds
open DynThreshRD DynThreshRD.SparseDesign MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
private lemma Y0 (j : ℕ) (z : EReal) : Yt (observations j z) 0 = j := by simp [observations,fill,Yt]
private lemma Ys (t j : ℕ) (z : EReal) : Yt (observations j z) (t+1) = ret (t+1) j := by
  simp [observations,fill,Yt,marked]
private lemma calc_raw (t : ℕ) (v : ℕ → ℝ)
    (hv : ∀ j z, Yt (observations j z) t = v j) :
    (∫⁻ ω, ‖Yt ω t‖ₑ ^2 ∂law model 0) = ∫⁻ j, ENNReal.ofReal (v j ^ 2) ∂geom := by
  have m : Measurable (fun ω : ℕ → Obs => ‖Yt ω t‖ₑ^2) :=
    ((measurable_snd.snd.comp (measurable_pi_apply _)).enorm.pow_const 2)
  rw [sparse_path_laws.1,trajectoryMixture,Measure.lintegral_bind Measurable.of_discrete.aemeasurable m.aemeasurable]
  apply lintegral_congr
  intro j
  have mo : Measurable (observations j) := measurable_fill _ _
  rw [lintegral_map m mo]
  change (∫⁻ z, ‖Yt (observations j z) t‖ₑ ^ 2 ∂scheduled j) = _
  simp only [hv,lintegral_const,measure_univ,mul_one,Real.enorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
private lemma iGeom : Integrable (fun j : ℕ => ((j:ℝ)+1)^2) geom := by
  unfold geom
  rw [integrable_geometricMeasure_iff (by intro h; have hh := congrArg Subtype.val h; norm_num at hh)]
  have h (n : ℕ) := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) n (r := 1/2) (by norm_num))
  have g := ((h 2).add ((h 1).mul_left 2)).add (h 0)
  apply (g.mul_right (1/2 : ℝ)).congr
  intro j
  norm_num [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ((j:ℝ)+1))]
  ring
private lemma bound_ret (t j : ℕ) : ret t j ^ 2 ≤ 1 + if 2*t ≤ j then (4:ℝ)^t else 0 := by
  classical
  unfold ret signal
  by_cases ha : active (j/2) ∧ j%2=0
  · rw [if_pos ha,show slot j = j/2 from if_pos ha.1]
    by_cases ht : t = j/2
    · rw [if_pos ht,if_pos (by omega),←ht]
      have e : (width t)⁻¹ ^ 2 = (4:ℝ)^t := by simp only [width, one_div,inv_pow,inv_inv]; rw [←pow_mul,Nat.mul_comm t 2,pow_mul]; norm_num
      linarith
    · rw [if_neg ht]; split_ifs <;> simp <;> positivity
  · rw [if_neg ha]; split_ifs <;> simp <;> positivity

theorem solution : ∃ C : ℝ, ∀ t : ℕ, (∫⁻ ω, ‖Yt ω t‖ₑ ^ 2 ∂law model 0) ≤ ENNReal.ofReal C := by
  use max initBound 2
  intro t
  cases t with
  | zero =>
    rw [calc_raw 0 (fun j => j) Y0]
    calc
      _ ≤ ∫⁻ j, ENNReal.ofReal (((j:ℝ)+1)^2) ∂geom := by apply lintegral_mono; intro j; apply ENNReal.ofReal_le_ofReal; nlinarith [Nat.cast_nonneg (α := ℝ) j]
      _ ≤ _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal iGeom (.of_forall fun _ => sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal ((show (∫ j, ((j:ℝ)+1)^2 ∂geom) ≤ initBound by unfold initBound; linarith).trans (le_max_left _ _))
  | succ t =>
    rw [calc_raw (t+1) (ret (t+1)) (Ys t)]
    let D (j : ℕ) := ENNReal.ofReal (1 + if 2*(t+1) ≤ j then (4:ℝ)^(t+1) else 0)
    calc
      _ ≤ ∫⁻ j, D j ∂geom := lintegral_mono fun j => ENNReal.ofReal_le_ofReal (bound_ret _ _)
      _ = 2 := by
        have ml : Measurable (fun ω => ⌊Yt ω 0⌋₊) := (measurable_snd.snd.comp (measurable_pi_apply _)).nat_floor
        rw [← (sparse_label_envelope (t+1)).1,lintegral_map (Measurable.of_discrete (f := D)) ml]
        exact (sparse_label_envelope (t+1)).2
      _ ≤ _ := by exact_mod_cast (show ENNReal.ofReal 2 ≤ ENNReal.ofReal (max initBound 2) from ENNReal.ofReal_le_ofReal (le_max_right _ _))
