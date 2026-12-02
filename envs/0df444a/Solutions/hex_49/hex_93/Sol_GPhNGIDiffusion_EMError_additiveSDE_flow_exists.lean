-- Prove2me | solution 1 for GPhNGIDiffusion.EMError.additiveSDE_flow_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:03:04.171866+00:00
-- url     : https://prove2.me/submissions/a496009b-03a2-47b8-9854-e94e8c6ca07c

import Mathlib
import Definitions.hex_9c.hex_cb.Def_GPhNGIDiffusion_EMError_Diffusion

open MeasureTheory Set Filter
open scoped NNReal Topology Nat

namespace PicardX

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (b : E → E) (W : ℝ → E) (x : E)

/-- Picard iterates of `y(s) = x + ∫₀ˢ b(y r) dr + W s`. -/
noncomputable def pic : ℕ → ℝ → E
  | 0 => fun s => x + W s
  | n + 1 => fun s => x + (∫ r in (0 : ℝ)..s, b (pic n r)) + W s

variable {b W x}
variable {K : ℝ≥0} (hb : LipschitzWith K b) (hW : Continuous W)

include hb hW in
lemma pic_cont : ∀ n, Continuous (pic b W x n)
  | 0 => continuous_const.add hW
  | n + 1 => by
    have h := hb.continuous.comp (pic_cont n)
    exact (continuous_const.add (intervalIntegral.continuous_primitive
      (fun a c => h.intervalIntegrable a c) 0)).add hW

include hb hW in
lemma pic_step (n : ℕ) (s : ℝ) :
    pic b W x (n + 2) s - pic b W x (n + 1) s =
      ∫ r in (0 : ℝ)..s, (b (pic b W x (n + 1) r) - b (pic b W x n r)) := by
  have h1 : IntervalIntegrable (fun r => b (pic b W x (n + 1) r)) volume 0 s :=
    (hb.continuous.comp (pic_cont (x := x) hb hW (n + 1))).intervalIntegrable 0 s
  have h0 : IntervalIntegrable (fun r => b (pic b W x n r)) volume 0 s :=
    (hb.continuous.comp (pic_cont (x := x) hb hW n)).intervalIntegrable 0 s
  rw [intervalIntegral.integral_sub h1 h0]
  simp only [pic]
  abel

include hb hW in
lemma pic_diff (T M : ℝ) (hM : ∀ s ∈ Icc 0 T, ‖pic b W x 1 s - pic b W x 0 s‖ ≤ M) :
    ∀ n : ℕ, ∀ s ∈ Icc 0 T, ‖pic b W x (n + 1) s - pic b W x n s‖ ≤ M * ((K * s) ^ n / n !) := by
  intro n
  induction n with
  | zero => intro s hs; simpa using hM s hs
  | succ n ih =>
    intro s hs
    rw [pic_step hb hW]
    have hbd : ∀ r ∈ Ioc (0 : ℝ) s, ‖b (pic b W x (n + 1) r) - b (pic b W x n r)‖ ≤
        K * (M * ((K * r) ^ n / n !)) := by
      intro r hr
      have hr' : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.trans hs.2⟩
      calc ‖b (pic b W x (n + 1) r) - b (pic b W x n r)‖
          ≤ K * ‖pic b W x (n + 1) r - pic b W x n r‖ := by
            rw [← dist_eq_norm, ← dist_eq_norm]; exact hb.dist_le_mul _ _
        _ ≤ K * (M * ((K * r) ^ n / n !)) := by
            gcongr; exact ih r hr'
    refine (intervalIntegral.norm_integral_le_of_norm_le hs.1
      (ae_of_all _ hbd) (Continuous.intervalIntegrable (by fun_prop) _ _)).trans (le_of_eq ?_)
    have : ∀ r : ℝ, (K : ℝ) * (M * ((K * r) ^ n / n !)) = (K ^ (n + 1) * M / n !) * r ^ n := by
      intro r; rw [mul_pow]; ring
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
    push_cast
    field_simp
    ring

variable [CompleteSpace E]

include hb hW in
lemma exists_M (T : ℝ) : ∃ M, 0 ≤ M ∧ ∀ s ∈ Icc 0 T, ‖pic b W x 1 s - pic b W x 0 s‖ ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((pic_cont (x := x) hb hW 1).sub (pic_cont (x := x) hb hW 0)).continuousOn
  exact ⟨max C 0, le_max_right _ _, fun s hs => (hC s hs).trans (le_max_left _ _)⟩

lemma u_summable (M T : ℝ) : Summable fun n : ℕ => M * ((K * T) ^ n / n !) :=
  (Real.summable_pow_div_factorial _).mul_left M

include hb hW in
lemma diff_le_u (T M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ s ∈ Icc 0 T, ‖pic b W x 1 s - pic b W x 0 s‖ ≤ M) (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T) :
    ‖pic b W x (n + 1) s - pic b W x n s‖ ≤ M * ((K * T) ^ n / n !) := by
  refine (pic_diff hb hW T M hM n s hs).trans ?_
  have h1 : (0 : ℝ) ≤ K * s := mul_nonneg K.2 hs.1
  have h2 : (K : ℝ) * s ≤ K * T := mul_le_mul_of_nonneg_left hs.2 K.2
  gcongr

/-- the limit of the Picard iterates -/
noncomputable def lim (s : ℝ) : E := pic b W x 0 s + ∑' n, (pic b W x (n + 1) s - pic b W x n s)

include hb hW in
lemma tendsto_pic (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun n => pic b W x n s) atTop (𝓝 (lim (b := b) (W := W) (x := x) s)) := by
  obtain ⟨M, hM0, hM⟩ := exists_M (x := x) hb hW s
  have hsum : Summable fun n => pic b W x (n + 1) s - pic b W x n s :=
    Summable.of_norm_bounded (u_summable (K := K) M s)
      fun n => diff_le_u hb hW s M hM0 hM n s ⟨hs, le_rfl⟩
  have h := (hsum.hasSum.tendsto_sum_nat).const_add (pic b W x 0 s)
  refine h.congr fun n => ?_
  rw [Finset.sum_range_sub (fun n => pic b W x n s)]
  abel

include hb hW in
lemma lim_contOn (T : ℝ) : ContinuousOn (lim (b := b) (W := W) (x := x)) (Icc 0 T) := by
  obtain ⟨M, hM0, hM⟩ := exists_M (x := x) hb hW T
  refine (pic_cont (x := x) hb hW 0).continuousOn.add ?_
  exact continuousOn_tsum (fun n => ((pic_cont (x := x) hb hW (n + 1)).sub
    (pic_cont (x := x) hb hW n)).continuousOn) (u_summable (K := K) M T)
    (fun n s hs => diff_le_u hb hW T M hM0 hM n s hs)

include hb hW in
lemma pic_bound (T : ℝ) (hT : 0 ≤ T) : ∃ C, ∀ n, ∀ s ∈ Icc 0 T, ‖pic b W x n s‖ ≤ C := by
  obtain ⟨M, hM0, hM⟩ := exists_M (x := x) hb hW T
  obtain ⟨Cp, hCp⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (pic_cont (x := x) hb hW 0).continuousOn (s := Icc 0 T)
  refine ⟨Cp + ∑' n, M * ((K * T) ^ n / n !), fun n s hs => ?_⟩
  have hsub : pic b W x n s - pic b W x 0 s = ∑ i ∈ Finset.range n,
      (pic b W x (i + 1) s - pic b W x i s) :=
    (Finset.sum_range_sub (fun n => pic b W x n s) n).symm
  have hle : ‖pic b W x n s - pic b W x 0 s‖ ≤ ∑' n, M * ((K * T) ^ n / n !) := by
    rw [hsub]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => diff_le_u hb hW T M hM0 hM i s hs).trans ?_
    exact (u_summable (K := K) M T).sum_le_tsum _ fun i _ => by
      have : (0:ℝ) ≤ K * T := mul_nonneg K.2 hT
      positivity
  calc ‖pic b W x n s‖ = ‖pic b W x 0 s + (pic b W x n s - pic b W x 0 s)‖ := by congr 1; abel
    _ ≤ ‖pic b W x 0 s‖ + ‖pic b W x n s - pic b W x 0 s‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (hCp s hs) hle

include hb hW in
lemma lim_eq (s : ℝ) (hs : 0 ≤ s) :
    lim (b := b) (W := W) (x := x) s =
      x + (∫ r in (0 : ℝ)..s, b (lim (b := b) (W := W) (x := x) r)) + W s := by
  have h1 := (tendsto_pic (x := x) hb hW s hs).comp (tendsto_add_atTop_nat 1)
  obtain ⟨C, hC⟩ := pic_bound (x := x) hb hW s hs
  have h2 : Tendsto (fun n => ∫ r in (0 : ℝ)..s, b (pic b W x n r)) atTop
      (𝓝 (∫ r in (0 : ℝ)..s, b (lim (b := b) (W := W) (x := x) r))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => ‖b 0‖ + K * C) (Eventually.of_forall fun n =>
        (hb.continuous.comp (pic_cont (x := x) hb hW n)).aestronglyMeasurable)
      (Eventually.of_forall fun n => ae_of_all _ fun r hr => ?_) intervalIntegrable_const
      (ae_of_all _ fun r hr => ?_)
    · rw [uIoc_of_le hs] at hr
      have hbz : ‖b (pic b W x n r)‖ ≤ ‖b 0‖ + K * ‖pic b W x n r‖ := by
        have := hb.dist_le_mul (pic b W x n r) 0
        rw [dist_eq_norm, dist_eq_norm, sub_zero] at this
        calc ‖b (pic b W x n r)‖ = ‖b 0 + (b (pic b W x n r) - b 0)‖ := by congr 1; abel
          _ ≤ ‖b 0‖ + ‖b (pic b W x n r) - b 0‖ := norm_add_le _ _
          _ ≤ _ := by linarith
      have := hC n r ⟨hr.1.le, hr.2⟩
      have hK := K.2
      nlinarith
    · rw [uIoc_of_le hs] at hr
      exact (hb.continuous.tendsto _).comp (tendsto_pic (x := x) hb hW r hr.1.le)
  have h3 : Tendsto (fun n => pic b W x (n + 1) s) atTop
      (𝓝 (x + (∫ r in (0 : ℝ)..s, b (lim (b := b) (W := W) (x := x) r)) + W s)) :=
    ((h2.const_add x).add_const (W s))
  exact tendsto_nhds_unique h1 h3

end PicardX

open PicardX in
theorem PicardX.exists_sol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : E → E) (K : ℝ≥0) (hb : LipschitzWith K b) (w : ℝ≥0 → E) (hw : Continuous w) (x : E) :
    ∃ y : ℝ≥0 → E, Continuous y ∧
      ∀ t : ℝ≥0, y t = x + (∫ s in (0 : ℝ)..(t : ℝ), b (y (Real.toNNReal s))) + w t := by
  set W : ℝ → E := fun s => w s.toNNReal
  have hW : Continuous W := hw.comp continuous_real_toNNReal
  refine ⟨fun t => lim (b := b) (W := W) (x := x) t, ?_, fun t => ?_⟩
  · have hc : ContinuousOn (lim (b := b) (W := W) (x := x)) (Ici 0) := by
      intro t ht
      have ht' : (0 : ℝ) ≤ t := ht
      have := lim_contOn (x := x) hb hW (t + 1) t ⟨ht', by linarith⟩
      refine this.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Iio (t + 1), isOpen_Iio,
        by simp, fun y hy => ⟨hy.2, hy.1.le⟩⟩)
    exact hc.comp_continuous NNReal.continuous_coe fun t => t.2
  · show lim (b := b) (W := W) (x := x) (t : ℝ) = _
    rw [lim_eq (x := x) hb hW t t.2]
    have hWt : W t = w t := by simp [W]
    rw [hWt]
    congr 2
    refine intervalIntegral.integral_congr fun r hr => ?_
    have hr0 : 0 ≤ r := by
      rcases Set.mem_uIcc.1 hr with h | h
      · exact h.1
      · exact le_trans t.2 h.1
    simp [Real.coe_toNNReal r hr0]

open MeasureTheory
open scoped NNReal

open GPhNGIDiffusion.EMError in
theorem solution {d : ℕ} {Ω : Type*}
    (b : EthierKurtz.SDEState d → EthierKurtz.SDEState d) (K : ℝ≥0) (hb : LipschitzWith K b)
    (σ : Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → EthierKurtz.SDEState d)
    (hB : ∀ ω, Continuous fun t => B t ω) :
    ∃ X : EthierKurtz.SDEState d → ℝ≥0 → Ω → EthierKurtz.SDEState d,
      ∀ x, SolvesAdditiveSDE b σ B (X x) x := by
  have hmv : Continuous (mv σ) := by
    have : mv σ = fun v => Matrix.toEuclideanCLM (𝕜 := ℝ) σ v := by funext v; rfl
    rw [this]; exact (Matrix.toEuclideanCLM (𝕜 := ℝ) σ).continuous
  have hex : ∀ x ω, ∃ y : ℝ≥0 → EthierKurtz.SDEState d, Continuous y ∧
      ∀ t : ℝ≥0, y t = x + (∫ s in (0 : ℝ)..(t : ℝ), b (y (Real.toNNReal s))) + mv σ (B t ω) :=
    fun x ω => PicardX.exists_sol b K hb (fun t => mv σ (B t ω)) (hmv.comp (hB ω)) x
  choose X hXc hXe using hex
  exact ⟨fun x t ω => X x ω t, fun x => ⟨fun ω => hXc x ω, fun ω t => hXe x ω t⟩⟩

