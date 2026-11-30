-- Prove2me | solution 1 for MinimaxAltRegret.Main.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:20:52.32535+00:00
-- url     : https://prove2.me/submissions/0f423a29-25aa-403d-af5a-4c936b3f008b

import Mathlib
import Theorems.hex_6f.hex_f6.Thm_MinimaxAltRegret_Main_lemma_B_1
import Theorems.hex_de.hex_83.Thm_MinimaxAltRegret_Main_cube_short_horizon_lower_bound
import Theorems.hex_12.hex_65.Thm_MinimaxAltRegret_Main_disk_product_lower_bound

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main.E1thm41

open MinimaxAltRegret.Main

lemma continuous_coordinate (d k : ℕ) : Continuous (fun x : Point d => coordinate x k) := by
  unfold coordinate; split_ifs <;> fun_prop

lemma coordinate_comb (d k : ℕ) (a b : ℝ) (x y : Point d) :
    coordinate (a • x + b • y) k = a * coordinate x k + b * coordinate y k := by
  unfold coordinate; split_ifs <;> simp

lemma abs_coordinate_le_norm (d k : ℕ) (x : Point d) : |coordinate x k| ≤ ‖x‖ := by
  unfold coordinate; split_ifs
  · rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le x _
  · simp

def cube (d : ℕ) : Set (Point d) := {x | ∀ i, |x i| ≤ 1}

def diskProd (d : ℕ) : Set (Point d) :=
  {x | (∀ k < d/2, (coordinate x (2*k))^2 + (coordinate x (2*k+1))^2 ≤ 1) ∧
      (d % 2 = 1 → |coordinate x (d-1)| ≤ 1)}

lemma abs_comb_le (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |a * u + b * v| ≤ 1 := by
  calc |a * u + b * v| ≤ |a * u| + |b * v| := abs_add_le _ _
    _ = a * |u| + b * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := by gcongr
    _ = 1 := by linarith

lemma convex_cube (d : ℕ) : Convex ℝ (cube d) := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact abs_comb_le a b _ _ ha hb hab (hx i) (hy i)

lemma convex_diskProd (d : ℕ) : Convex ℝ (diskProd d) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun k hk => ?_, fun hd => ?_⟩
  · rw [coordinate_comb, coordinate_comb]
    have h1 := hx.1 k hk; have h2 := hy.1 k hk
    set x0 := coordinate x (2*k); set x1 := coordinate x (2*k+1)
    set y0 := coordinate y (2*k); set y1 := coordinate y (2*k+1)
    have hb' : b = 1 - a := by linarith
    subst hb'
    have key : (a * x0 + (1-a) * y0)^2 + (a * x1 + (1-a) * y1)^2 =
        a * (x0^2 + x1^2) + (1-a) * (y0^2+y1^2) - a*(1-a)*((x0-y0)^2 + (x1-y1)^2) := by ring
    rw [key]
    have : 0 ≤ a*(1-a)*((x0-y0)^2 + (x1-y1)^2) := by positivity
    nlinarith
  · rw [coordinate_comb]
    exact abs_comb_le a b _ _ ha hb hab (hx.2 hd) (hy.2 hd)

lemma isClosed_cube (d : ℕ) : IsClosed (cube d) := by
  have : cube d = ⋂ i : Fin d, {x : Point d | |x i| ≤ 1} := by ext x; simp [cube]
  rw [this]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

lemma isClosed_diskProd (d : ℕ) : IsClosed (diskProd d) := by
  have : diskProd d = (⋂ k : ℕ, {x : Point d | k < d/2 →
      (coordinate x (2*k))^2 + (coordinate x (2*k+1))^2 ≤ 1}) ∩
      {x | d % 2 = 1 → |coordinate x (d-1)| ≤ 1} := by
    ext x; simp [diskProd]
  rw [this]
  refine IsClosed.inter (isClosed_iInter fun k => ?_) ?_
  · by_cases h : k < d/2
    · simp only [h, true_implies]
      have := continuous_coordinate d (2*k); have := continuous_coordinate d (2*k+1)
      exact isClosed_le (by fun_prop) continuous_const
    · simp [h]
  · by_cases h : d % 2 = 1
    · simp only [h, true_implies]
      have := continuous_coordinate d (d-1)
      exact isClosed_le (by fun_prop) continuous_const
    · simp [h]

lemma cube_subset_ball (d : ℕ) : cube d ⊆ Metric.closedBall 0 (Real.sqrt d) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  apply Real.le_sqrt_of_sq_le
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ i, x i ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        have := hx i; rw [abs_le] at this; nlinarith
    _ = d := by simp

lemma diskProd_subset_cube (d : ℕ) : diskProd d ⊆ cube d := by
  intro x hx i
  have hi := i.isLt
  by_cases h : (i : ℕ) < 2 * (d/2)
  · have hk : (i : ℕ) / 2 < d / 2 := by omega
    have h1 := hx.1 _ hk
    rcases Nat.even_or_odd (i : ℕ) with ⟨r, hr⟩ | ⟨r, hr⟩
    · have e : 2 * ((i:ℕ)/2) = i := by omega
      rw [e] at h1
      have : coordinate x i = x i := by simp [coordinate, hi]
      rw [this] at h1
      have : x i ^ 2 ≤ 1 := by nlinarith [sq_nonneg (coordinate x ((i:ℕ)+1))]
      rw [abs_le]; constructor <;> nlinarith
    · have e : 2 * ((i:ℕ)/2) + 1 = i := by omega
      rw [e] at h1
      have : coordinate x i = x i := by simp [coordinate, hi]
      rw [this] at h1
      have : x i ^ 2 ≤ 1 := by nlinarith [sq_nonneg (coordinate x (2 * ((i:ℕ)/2)))]
      rw [abs_le]; constructor <;> nlinarith
  · have hd : d % 2 = 1 := by omega
    have e : (i : ℕ) = d - 1 := by omega
    have h1 := hx.2 hd
    have : coordinate x (d-1) = x i := by
      have hlt : d - 1 < d := by omega
      have hfin : (⟨d-1, hlt⟩ : Fin d) = i := Fin.ext e.symm
      simp only [coordinate]; rw [dif_pos hlt, hfin]
    rwa [this] at h1

lemma ball_subset_cube (d : ℕ) : Metric.ball (0 : Point d) (1/2) ⊆ cube d := by
  intro x hx i
  rw [Metric.mem_ball, dist_zero_right] at hx
  have := PiLp.norm_apply_le x i
  rw [Real.norm_eq_abs] at this; linarith

lemma ball_subset_diskProd (d : ℕ) : Metric.ball (0 : Point d) (1/2) ⊆ diskProd d := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hn := norm_nonneg x
  refine ⟨fun k _ => ?_, fun _ => ?_⟩
  · have h1 := abs_coordinate_le_norm d (2*k) x
    have h2 := abs_coordinate_le_norm d (2*k+1) x
    have e1 : (coordinate x (2*k))^2 ≤ 1/4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (coordinate x (2*k))]
    have e2 : (coordinate x (2*k+1))^2 ≤ 1/4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (coordinate x (2*k+1))]
    linarith
  · have := abs_coordinate_le_norm d (d-1) x; linarith

theorem main : ∀ d T : ℕ, convexBody (hardDomain d T) := by
  intro d T
  have hbody : ∀ S : Set (Point d), IsClosed S → S ⊆ cube d → Convex ℝ S →
      Metric.ball (0 : Point d) (1/2) ⊆ S → convexBody S := by
    intro S hc hs hconv hball
    refine ⟨Metric.isCompact_of_isClosed_isBounded hc
      (Metric.isBounded_closedBall.subset (hs.trans (cube_subset_ball d))), hconv,
      ⟨0, ?_⟩⟩
    exact interior_mono hball (by rw [Metric.isOpen_ball.interior_eq]; simp)
  unfold hardDomain
  split_ifs
  · exact hbody _ (isClosed_diskProd d) (diskProd_subset_cube d) (convex_diskProd d)
      (ball_subset_diskProd d)
  · exact hbody _ (isClosed_cube d) le_rfl (convex_cube d) (ball_subset_cube d)



lemma diskConstant_pos : 0 < diskConstant := by
  unfold diskConstant
  have : 0 < Real.log 65536 := Real.log_pos (by norm_num)
  positivity

lemma ocoConstant_pos : 0 < ocoConstant := by
  unfold ocoConstant
  exact lt_min (by have := diskConstant_pos; linarith) (by norm_num)

lemma long_arith (d T : ℕ) (hd : 2 ≤ d) (hT : 5 * (d / 2) ≤ T) :
    ocoConstant * (d : ℝ) * Real.log (1 + (T : ℝ) / (d : ℝ)) ≤
      ((d / 2 : ℕ) : ℝ) * (diskConstant * Real.log ((T / (d / 2) : ℕ) : ℝ)) := by
  set m := d / 2 with hm
  set H := T / m with hH
  have hm1 : 0 < m := by omega
  have h5 : 5 ≤ H := (Nat.le_div_iff_mul_le hm1).2 (by linarith [Nat.mul_comm 5 m])
  have hlt : T < H * m + m := Nat.lt_div_mul_add hm1
  have h2m : 2 * m ≤ d := by omega
  have hTd : T ≤ H * d := by nlinarith
  have hm3 : (d : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (show d ≤ 3 * m by omega)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hHr : (5 : ℝ) ≤ H := by exact_mod_cast h5
  have hTdr : (T : ℝ) / d ≤ H := by
    rw [div_le_iff₀ hdpos]; exact_mod_cast hTd
  have hlog : Real.log (1 + (T : ℝ) / d) ≤ 2 * Real.log H := by
    rw [← Real.log_rpow (by linarith), show ((H : ℝ) ^ (2 : ℝ)) = (H : ℝ) ^ 2 by norm_cast]
    apply Real.log_le_log (by positivity)
    nlinarith
  have hlog0 : 0 ≤ Real.log (1 + (T : ℝ) / d) := Real.log_nonneg (by
    have : 0 ≤ (T : ℝ) / d := by positivity
    linarith)
  have hc := diskConstant_pos
  have hoc : ocoConstant ≤ diskConstant / 6 := min_le_left _ _
  have hlH : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
  calc ocoConstant * (d : ℝ) * Real.log (1 + (T : ℝ) / d)
      ≤ diskConstant / 6 * (d : ℝ) * Real.log (1 + (T : ℝ) / d) := by
        gcongr
    _ ≤ diskConstant / 6 * (d : ℝ) * (2 * Real.log H) := by gcongr
    _ = diskConstant * ((d : ℝ) / 3) * Real.log H := by ring
    _ ≤ diskConstant * (m : ℝ) * Real.log H := by gcongr; linarith
    _ = (m : ℝ) * (diskConstant * Real.log H) := by ring

lemma short_arith (d T : ℕ) (hd : 2 ≤ d) (hT : ¬ 5 * (d / 2) ≤ T) :
    ocoConstant * (d : ℝ) * Real.log (1 + (T : ℝ) / (d : ℝ)) ≤ (min (T : ℝ) (d : ℝ)) / 2 := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hT5 : (2 : ℝ) * T < 5 * d := by exact_mod_cast (show 2 * T < 5 * d by omega)
  have hx0 : 0 ≤ (T : ℝ) / d := by positivity
  have hx : (T : ℝ) / d < 5 / 2 := by rw [div_lt_iff₀ hdpos]; linarith
  have hlog0 : 0 ≤ Real.log (1 + (T : ℝ) / d) := Real.log_nonneg (by linarith)
  have hlogx : Real.log (1 + (T : ℝ) / d) ≤ (T : ℝ) / d := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + (T : ℝ) / d by linarith)
    linarith
  have hlog2 : Real.log (1 + (T : ℝ) / d) ≤ 2 := by
    have he := Real.exp_one_gt_d9
    have : (1 + (T : ℝ) / d) ≤ Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [this]; nlinarith
    calc Real.log (1 + (T : ℝ) / d) ≤ Real.log (Real.exp 2) :=
          Real.log_le_log (by linarith) this
      _ = 2 := Real.log_exp 2
  have hoc : ocoConstant ≤ 1 / 4 := min_le_right _ _
  have hA : (d : ℝ) * Real.log (1 + (T : ℝ) / d) ≤ T := by
    calc (d : ℝ) * Real.log (1 + (T : ℝ) / d) ≤ d * ((T : ℝ) / d) := by gcongr
      _ = T := by field_simp
  have hB : (d : ℝ) * Real.log (1 + (T : ℝ) / d) ≤ 2 * d := by nlinarith
  have hmin : (d : ℝ) * Real.log (1 + (T : ℝ) / d) ≤ 2 * min (T : ℝ) (d : ℝ) := by
    rcases le_total (T : ℝ) d with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hprod : 0 ≤ (d : ℝ) * Real.log (1 + (T : ℝ) / d) := by positivity
  calc ocoConstant * (d : ℝ) * Real.log (1 + (T : ℝ) / d)
      = ocoConstant * ((d : ℝ) * Real.log (1 + (T : ℝ) / d)) := by ring
    _ ≤ 1 / 4 * ((d : ℝ) * Real.log (1 + (T : ℝ) / d)) := by gcongr
    _ ≤ (min (T : ℝ) (d : ℝ)) / 2 := by linarith

end MinimaxAltRegret.Main.E1thm41

open MinimaxAltRegret.Main in
theorem solution :
  0 < ocoConstant ∧ ∀ (d T : ℕ), 2 ≤ d → 1 ≤ T →
  ∃ X : Set (Point d), X = hardDomain d T ∧ convexBody X ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (learner : HistoryLearner X (Point d → ℝ) Ω),
      ∃ f : ℕ → Point d → ℝ, continuousLosses01 X T f ∧
        Integrable (fun ω => alternatingRegret X T f
          (fun t => (response learner f t ω).val)) μ ∧
        ocoConstant*(d : ℝ)*Real.log (1+(T : ℝ)/(d : ℝ)) ≤
          ∫ ω, alternatingRegret X T f (fun t => (response learner f t ω).val) ∂μ := by
  refine ⟨MinimaxAltRegret.Main.E1thm41.ocoConstant_pos, fun d T hd _ =>
    ⟨hardDomain d T, rfl, MinimaxAltRegret.Main.E1thm41.main d T, fun Ω _ μ _ learner => ?_⟩⟩
  by_cases hreg : 5 * (d / 2) ≤ T
  · have hX : hardDomain d T =
        {x | (∀ k < d/2, (coordinate x (2*k))^2 + (coordinate x (2*k+1))^2 ≤ 1) ∧
          (d % 2 = 1 → |coordinate x (d-1)| ≤ 1)} := by
      unfold hardDomain; rw [if_pos hreg]
    obtain ⟨f, h1, h2, h3⟩ := disk_product_lower_bound diskConstant lemma_B_1.2 d T hd hreg
      (hardDomain d T) hX Ω μ learner
    exact ⟨f, h1, h2, le_trans (MinimaxAltRegret.Main.E1thm41.long_arith d T hd hreg) h3⟩
  · have hX : hardDomain d T = {x | ∀ i, |x i| ≤ 1} := by
      unfold hardDomain; rw [if_neg hreg]
    obtain ⟨f, h1, h2, h3⟩ := cube_short_horizon_lower_bound d T (hardDomain d T) hX Ω μ learner
    exact ⟨f, h1, h2, le_trans (MinimaxAltRegret.Main.E1thm41.short_arith d T hd hreg) h3⟩
