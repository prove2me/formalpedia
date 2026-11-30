-- Prove2me | solution 1 for GaussProcSparsify.Optimal.lemma_23
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:24:35.155984+00:00
-- url     : https://prove2.me/submissions/75db1b3b-070a-4258-bd8d-27e75079c820

import Mathlib
import Definitions.hex_87.hex_8a.Def_GaussProcSparsify_Optimal_Curves

open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction

namespace F9

open GaussProcSparsify.Optimal

theorem F9_ae_ne' (c : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ c := by
  rw [ae_iff]; simp

section Euler
variable {N : ℕ} (F : ℝ × Vec N → Vec N) (a₀ : Vec N)

noncomputable def F9_x (k : ℕ) : ℕ → Vec N
  | 0 => a₀
  | j + 1 => F9_x k j + (1 / ((k : ℝ) + 1)) • F ((j : ℝ) / ((k : ℝ) + 1), F9_x k j)

noncomputable def F9_d (k : ℕ) (s : ℝ) : Vec N :=
  F ((⌊s * ((k : ℝ) + 1)⌋₊ : ℝ) / ((k : ℝ) + 1), F9_x F a₀ k ⌊s * ((k : ℝ) + 1)⌋₊)

noncomputable def F9_a (k : ℕ) (θ : ℝ) : Vec N := a₀ + ∫ s in (0 : ℝ)..θ, F9_d F a₀ k s

theorem F9_d_meas (k : ℕ) : Measurable (F9_d F a₀ k) := by
  have : F9_d F a₀ k = (fun j : ℕ => F ((j : ℝ) / ((k : ℝ) + 1), F9_x F a₀ k j)) ∘
      (fun s : ℝ => ⌊s * ((k : ℝ) + 1)⌋₊) := rfl
  rw [this]
  exact measurable_from_nat.comp (Nat.measurable_floor.comp (measurable_id.mul_const _))

theorem F9_floor_div_mem (k : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ((⌊s * ((k : ℝ) + 1)⌋₊ : ℝ) / ((k : ℝ) + 1)) ∈ Icc (0 : ℝ) 1 ∧
    ((⌊s * ((k : ℝ) + 1)⌋₊ : ℝ) / ((k : ℝ) + 1)) ≤ s ∧
    s - ((⌊s * ((k : ℝ) + 1)⌋₊ : ℝ) / ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) ∧
    ⌊s * ((k : ℝ) + 1)⌋₊ ≤ k + 1 := by
  have hκ : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h0 : 0 ≤ s * ((k : ℝ) + 1) := mul_nonneg hs.1 hκ.le
  have hfl := Nat.floor_le h0
  have hlt := Nat.lt_floor_add_one (s * ((k : ℝ) + 1))
  have hle : (⌊s * ((k : ℝ) + 1)⌋₊ : ℝ) / ((k : ℝ) + 1) ≤ s := by
    rw [div_le_iff₀ hκ]; exact hfl
  refine ⟨⟨by positivity, hle.trans hs.2⟩, hle, ?_, ?_⟩
  · have : s - (⌊s * ((k : ℝ) + 1)⌋₊ : ℝ) / ((k : ℝ) + 1)
        = (s * ((k : ℝ) + 1) - ⌊s * ((k : ℝ) + 1)⌋₊) / ((k : ℝ) + 1) := by field_simp
    rw [this]
    exact div_le_div_of_nonneg_right (by linarith) hκ.le
  · have : (⌊s * ((k : ℝ) + 1)⌋₊ : ℝ) ≤ (k : ℝ) + 1 := hfl.trans (by nlinarith [hs.2])
    exact_mod_cast this


variable {M : ℝ} (hM : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ x : Vec N, ‖F (θ, x)‖ ≤ M)
include hM

theorem F9_d_bound (k : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ‖F9_d F a₀ k s‖ ≤ M :=
  hM _ (F9_floor_div_mem k hs).1 _

theorem F9_d_int (k : ℕ) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (F9_d F a₀ k) volume u v := by
  have hI : IntegrableOn (F9_d F a₀ k) (Icc (0 : ℝ) 1) volume := by
    refine Measure.integrableOn_of_bounded (M := M) (by simp)
      (F9_d_meas F a₀ k).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact F9_d_bound F a₀ hM k hs
  exact (hI.mono_set (uIcc_subset_Icc hu hv)).intervalIntegrable

theorem F9_a_sub (k : ℕ) {θ θ' : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hθ' : θ' ∈ Icc (0 : ℝ) 1) :
    F9_a F a₀ k θ - F9_a F a₀ k θ' = ∫ s in θ'..θ, F9_d F a₀ k s := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  unfold F9_a
  rw [add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (F9_d_int F a₀ hM k h0 hθ) (F9_d_int F a₀ hM k h0 hθ')]

theorem F9_a_lip (k : ℕ) {θ θ' : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hθ' : θ' ∈ Icc (0 : ℝ) 1) :
    ‖F9_a F a₀ k θ - F9_a F a₀ k θ'‖ ≤ M * |θ - θ'| := by
  rw [F9_a_sub F a₀ hM k hθ hθ']
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro s hs
  exact F9_d_bound F a₀ hM k (uIcc_subset_Icc hθ' hθ (uIoc_subset_uIcc hs))

theorem F9_a_grid (k : ℕ) : ∀ j : ℕ, j ≤ k + 1 →
    F9_a F a₀ k ((j : ℝ) / ((k : ℝ) + 1)) = F9_x F a₀ k j := by
  have hκ : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hmem : ∀ j : ℕ, j ≤ k + 1 → (j : ℝ) / ((k : ℝ) + 1) ∈ Icc (0 : ℝ) 1 := by
    intro j hj
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hκ]; exact_mod_cast hj
  intro j
  induction j with
  | zero => intro _; simp [F9_a, F9_x]
  | succ j ih =>
    intro hj
    have hj' : j ≤ k + 1 := by omega
    have e := F9_a_sub F a₀ hM k (hmem (j+1) hj) (hmem j hj')
    rw [ih hj'] at e
    rw [sub_eq_iff_eq_add'] at e
    rw [e, F9_x]
    congr 1
    have hc : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ uIoc ((j : ℝ) / ((k : ℝ) + 1)) (((j + 1 : ℕ) : ℝ) / ((k : ℝ) + 1)) →
        F9_d F a₀ k s = F ((j : ℝ) / ((k : ℝ) + 1), F9_x F a₀ k j) := by
      filter_upwards [F9_ae_ne' ((((j + 1 : ℕ) : ℝ) / ((k : ℝ) + 1)))] with s hne hs
      have hle : (j : ℝ) / ((k : ℝ) + 1) ≤ ((j + 1 : ℕ) : ℝ) / ((k : ℝ) + 1) := by
        apply div_le_div_of_nonneg_right _ hκ.le; push_cast; linarith
      rw [uIoc_of_le hle] at hs
      have h1 : (j : ℝ) < s * ((k : ℝ) + 1) := by rw [← div_lt_iff₀ hκ]; exact hs.1
      have h2 : s * ((k : ℝ) + 1) < (j : ℝ) + 1 := by
        have := lt_of_le_of_ne hs.2 hne
        rw [lt_div_iff₀ hκ] at this; push_cast at this; exact this
      have hfl : ⌊s * ((k : ℝ) + 1)⌋₊ = j := by
        rw [Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) j])]; exact ⟨h1.le, h2⟩
      simp only [F9_d, hfl]
    rw [intervalIntegral.integral_congr_ae hc, intervalIntegral.integral_const]
    congr 1
    push_cast; field_simp; ring

omit hM in
theorem F9_a_zero (k : ℕ) : F9_a F a₀ k 0 = a₀ := by simp [F9_a]

theorem F9_a_ball (k : ℕ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    F9_a F a₀ k θ ∈ Metric.closedBall a₀ M := by
  have h := F9_a_lip F a₀ hM k hθ ⟨le_rfl, zero_le_one⟩
  rw [F9_a_zero, sub_zero, abs_of_nonneg hθ.1] at h
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, zero_le_one⟩ a₀)
  nlinarith [hθ.2]

/-- grid point close to the polygon -/
theorem F9_grid_close (k : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖F9_x F a₀ k ⌊s * ((k : ℝ) + 1)⌋₊ - F9_a F a₀ k s‖ ≤ M / ((k : ℝ) + 1) := by
  obtain ⟨hm, hle, hdiff, hj⟩ := F9_floor_div_mem k hs
  rw [← F9_a_grid F a₀ hM k _ hj]
  have h := F9_a_lip F a₀ hM k hm hs
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, zero_le_one⟩ a₀)
  refine h.trans ?_
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  calc M * (s - _) ≤ M * (1 / ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_left hdiff hM0
    _ = M / ((k : ℝ) + 1) := by ring

end Euler

section Limit
variable {N : ℕ} (F : ℝ × Vec N → Vec N) (a₀ : Vec N)
variable {M : ℝ} (hM : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ x : Vec N, ‖F (θ, x)‖ ≤ M)
include hM

theorem F9_lipK (k : ℕ) :
    LipschitzWith M.toNNReal (fun t : Icc (0 : ℝ) 1 => F9_a F a₀ k t) := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, zero_le_one⟩ a₀)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, Real.coe_toNNReal _ hM0, Subtype.dist_eq, Real.dist_eq]
  exact F9_a_lip F a₀ hM k x.2 y.2

noncomputable def F9_fb (k : ℕ) : Icc (0 : ℝ) 1 →ᵇ Vec N :=
  BoundedContinuousFunction.mkOfCompact ⟨fun t => F9_a F a₀ k t, (F9_lipK F a₀ hM k).continuous⟩

theorem F9_fb_apply (k : ℕ) (t : Icc (0 : ℝ) 1) : F9_fb F a₀ hM k t = F9_a F a₀ k t := rfl

theorem F9_exists (hF : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ univ)) :
    ∃ A : ℝ → Vec N, IsODESolution F a₀ A := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, zero_le_one⟩ a₀)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set fb := F9_fb F a₀ hM with hfb
  have hcpt : IsCompact (closure (range fb)) := by
    apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall a₀ M) (isCompact_closedBall _ _)
    · rintro f t ⟨k, rfl⟩; exact F9_a_ball F a₀ hM k t.2
    · apply UniformEquicontinuous.equicontinuous
      apply LipschitzWith.uniformEquicontinuous _ M.toNNReal
      rintro ⟨f, k, rfl⟩; exact F9_lipK F a₀ hM k
  obtain ⟨g, hg, φ, hφ, hlim⟩ := hcpt.tendsto_subseq (fun k => subset_closure (mem_range_self k))
  have hgball : ∀ t, g t ∈ Metric.closedBall a₀ M := by
    intro t
    have : closure (range fb) ⊆ {f | f t ∈ Metric.closedBall a₀ M} :=
      closure_minimal (by rintro _ ⟨k, rfl⟩; exact F9_a_ball F a₀ hM k t.2)
        (Metric.isClosed_closedBall.preimage (continuous_eval_const t))
    exact this hg
  set G : ℝ → Vec N := fun s => F (projIcc 0 1 zero_le_one s, g (projIcc 0 1 zero_le_one s)) with hG
  have hGc : Continuous G := hF.comp_continuous
    (continuous_projIcc.subtype_val.prodMk (g.continuous.comp continuous_projIcc))
    (fun s => ⟨(projIcc 0 1 zero_le_one s).2, mem_univ _⟩)
  have hGb : ∀ s, ‖G s‖ ≤ M := fun s => hM _ (projIcc 0 1 zero_le_one s).2 _
  set A : ℝ → Vec N := fun θ => a₀ + ∫ s in (0 : ℝ)..θ, G s with hA
  have hkey : ∀ t : Icc (0 : ℝ) 1, g t = A t := by
    intro t
    apply eq_of_forall_dist_le
    intro ε hε
    have hC : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall a₀ M) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    have hUC := hC.uniformContinuousOn_of_continuous (hF.mono (prod_mono subset_rfl (subset_univ _)))
    rw [Metric.uniformContinuousOn_iff] at hUC
    obtain ⟨δ, hδ, hδF⟩ := hUC (ε / 2) (by positivity)
    obtain ⟨n1, hn1⟩ := (Metric.tendsto_atTop.1 hlim) (min (ε / 2) (δ / 2)) (by positivity)
    obtain ⟨n2, hn2⟩ := exists_nat_gt ((M + 1) * 2 / δ)
    set n := max n1 n2
    set k := φ n
    have hk : (n : ℝ) ≤ k := by exact_mod_cast hφ.id_le n
    have hdist : dist (fb k) g < min (ε / 2) (δ / 2) := hn1 n (le_max_left _ _)
    have hκ : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hkbig : (M + 1) / ((k : ℝ) + 1) < δ / 2 := by
      have h2 : ((n2 : ℕ) : ℝ) ≤ n := by exact_mod_cast le_max_right n1 n2
      have h3 : (M + 1) * 2 / δ < (k : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ hδ] at h3
      rw [div_lt_iff₀ hκ]; nlinarith
    have hpt : ∀ s ∈ Icc (0 : ℝ) 1, ‖F9_d F a₀ k s - G s‖ ≤ ε / 2 := by
      intro s hs
      have hgs : G s = F (s, g ⟨s, hs⟩) := by simp [hG, projIcc_of_mem zero_le_one hs]
      rw [hgs, ← dist_eq_norm]
      obtain ⟨hm, hle, hdiff, hj⟩ := F9_floor_div_mem k hs
      have hxball := F9_a_ball F a₀ hM k hm
      rw [F9_a_grid F a₀ hM k _ hj] at hxball
      apply le_of_lt
      apply hδF
      · exact ⟨hm, hxball⟩
      · exact ⟨hs, hgball _⟩
      · rw [Prod.dist_eq]
        apply max_lt
        · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
          have : 1 / ((k : ℝ) + 1) ≤ (M + 1) / ((k : ℝ) + 1) :=
            div_le_div_of_nonneg_right (by linarith) hκ.le
          linarith
        · have hc := F9_grid_close F a₀ hM k hs
          have hd2 : dist (F9_a F a₀ k s) (g ⟨s, hs⟩) ≤ dist (fb k) g := by
            rw [← F9_fb_apply F a₀ hM k ⟨s, hs⟩]
            exact BoundedContinuousFunction.dist_coe_le_dist _
          have : M / ((k : ℝ) + 1) ≤ (M + 1) / ((k : ℝ) + 1) :=
            div_le_div_of_nonneg_right (by linarith) hκ.le
          calc dist (F9_x F a₀ k ⌊s * (↑k + 1)⌋₊) (g ⟨s, hs⟩)
              ≤ dist (F9_x F a₀ k ⌊s * (↑k + 1)⌋₊) (F9_a F a₀ k s) + dist (F9_a F a₀ k s) (g ⟨s, hs⟩) :=
                dist_triangle _ _ _
            _ < δ / 2 + δ / 2 := by
                rw [dist_eq_norm]
                have := lt_of_lt_of_le hdist (min_le_right _ _)
                linarith
            _ = δ := by ring
    have hint : ‖F9_a F a₀ k t - A t‖ ≤ ε / 2 := by
      simp only [F9_a, hA, add_sub_add_left_eq_sub]
      rw [← intervalIntegral.integral_sub (F9_d_int F a₀ hM k h0 t.2) (hGc.intervalIntegrable _ _)]
      calc ‖∫ s in (0 : ℝ)..(t : ℝ), (F9_d F a₀ k s - G s)‖ ≤ ε / 2 * |(t : ℝ) - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const
              (fun s hs => hpt s (uIcc_subset_Icc h0 t.2 (uIoc_subset_uIcc hs)))
        _ ≤ ε / 2 := by
            rw [sub_zero, abs_of_nonneg t.2.1]
            have := t.2.2
            nlinarith
    have hd1 : dist (g t) (F9_a F a₀ k t) ≤ ε / 2 := by
      rw [dist_comm, ← F9_fb_apply F a₀ hM k t]
      exact (BoundedContinuousFunction.dist_coe_le_dist t).trans (hdist.le.trans (min_le_left _ _))
    calc dist (g t) (A t) ≤ dist (g t) (F9_a F a₀ k t) + dist (F9_a F a₀ k t) (A t) :=
          dist_triangle _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add hd1 (by rw [dist_eq_norm]; exact hint)
      _ = ε := by ring
  refine ⟨A, ?_, by simp [hA], ?_⟩
  · apply LipschitzOnWith.absolutelyContinuousOnInterval (K := M.toNNReal)
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, Real.coe_toNNReal _ hM0, Real.dist_eq]
    simp only [hA, add_sub_add_left_eq_sub]
    rw [intervalIntegral.integral_interval_sub_left (hGc.intervalIntegrable _ _)
      (hGc.intervalIntegrable _ _)]
    exact intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => hGb s)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    have hd : HasDerivAt A (G θ) θ := by
      have := (hGc.integral_hasStrictDerivAt 0 θ).hasDerivAt
      exact this.const_add a₀
    have : G θ = F (θ, A θ) := by
      simp only [hG, projIcc_of_mem zero_le_one hθ]
      rw [hkey ⟨θ, hθ⟩]
    rw [← this]
    exact hd.hasDerivWithinAt

end Limit

theorem F9_ac_inner {N : ℕ} {a : ℝ → Vec N} {x y : ℝ} (h : AbsolutelyContinuousOnInterval a x y)
    (v : Vec N) : AbsolutelyContinuousOnInterval (fun t => inner ℝ (a t) v) x y := by
  unfold AbsolutelyContinuousOnInterval at *
  have h2 := h.const_mul ‖v‖
  rw [mul_zero] at h2
  apply squeeze_zero (fun t ↦ ?_) (fun t ↦ ?_) h2
  · exact Finset.sum_nonneg (fun i hi ↦ by positivity)
  · rw [Finset.mul_sum]
    gcongr with i hi
    rw [Real.dist_eq, ← inner_sub_left, dist_eq_norm, mul_comm]
    exact abs_real_inner_le_norm _ _

theorem F9_ae_ne (c : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ c := by
  rw [ae_iff]; simp

theorem F9_interior {N : ℕ} (F : ℝ × Vec N → Vec N) (a₀ : Vec N) (a : ℝ → Vec N)
    (h : IsODESolution F a₀ a) :
    ∀ᵐ θ ∂(volume : Measure ℝ), θ ∈ Ioo (0:ℝ) 1 → HasDerivAt a (F (θ, a θ)) θ := by
  obtain ⟨-, -, hd⟩ := h
  rw [ae_restrict_iff' measurableSet_Icc] at hd
  filter_upwards [hd] with θ hθ hθI
  exact (hθ (Ioo_subset_Icc_self hθI)).hasDerivAt (Icc_mem_nhds hθI.1 hθI.2)

theorem F9_part2 {N : ℕ} (F : ℝ × Vec N → Vec N) (M : ℝ)
    (hM : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ x : Vec N, ‖F (θ, x)‖ ≤ M) (a₀ : Vec N) (a : ℝ → Vec N)
    (h : IsODESolution F a₀ a) :
    (∀ θ ∈ Icc (0 : ℝ) 1, ∀ θ' ∈ Icc (0 : ℝ) 1, ‖a θ - a θ'‖ ≤ M * |θ - θ'|) ∧
    (∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) 1)), ‖deriv a θ‖ ≤ M) := by
  have hint := F9_interior F a₀ a h
  refine ⟨?_, ?_⟩
  · intro θ hθ θ' hθ'
    set v := a θ - a θ' with hv
    have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, zero_le_one⟩ a₀)
    have hac : AbsolutelyContinuousOnInterval (fun t => inner ℝ (a t) v) θ' θ := by
      have h1 : AbsolutelyContinuousOnInterval a 0 1 := h.1
      apply F9_ac_inner
      exact h1.mono (uIcc_subset_uIcc (by rwa [uIcc_of_le zero_le_one]) (by rwa [uIcc_of_le zero_le_one]))
    have hftc := hac.integral_deriv_eq_sub
    have hbound : ‖∫ x in θ'..θ, deriv (fun t => inner ℝ (a t) v) x‖ ≤ (M * ‖v‖) * |θ - θ'| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
      filter_upwards [hint, F9_ae_ne 0, F9_ae_ne 1] with x hx h0 h1 hxI
      have hxI' : x ∈ Icc (0:ℝ) 1 := by
        have := uIoc_subset_uIcc hxI
        exact (uIcc_subset_uIcc (by rwa [uIcc_of_le zero_le_one] at *) (by rwa [uIcc_of_le zero_le_one] at *)
          |>.trans (by rw [uIcc_of_le zero_le_one])) this
      have hxo : x ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hxI'.1 (Ne.symm h0), lt_of_le_of_ne hxI'.2 h1⟩
      have hd := HasDerivAt.inner ℝ (hx hxo) (hasDerivAt_const x v)
      simp only [inner_zero_right, zero_add] at hd
      rw [hd.deriv, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hM x hxI' (a x)) (norm_nonneg _))
    rw [hftc] at hbound
    have hvv : inner ℝ (a θ) v - inner ℝ (a θ') v = ‖v‖ ^ 2 := by
      rw [← inner_sub_left, ← hv, real_inner_self_eq_norm_sq]
    rw [hvv, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hbound
    rcases eq_or_lt_of_le (norm_nonneg v) with h0 | hpos
    · rw [← h0]; positivity
    · have : ‖v‖ * ‖v‖ ≤ (M * |θ - θ'|) * ‖v‖ := by nlinarith
      exact le_of_mul_le_mul_right this hpos
  · filter_upwards [ae_restrict_of_ae hint, ae_restrict_of_ae (F9_ae_ne 0),
      ae_restrict_of_ae (F9_ae_ne 1), ae_restrict_mem measurableSet_Icc] with θ hθ h0 h1 hI
    have hxo : θ ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hI.1 (Ne.symm h0), lt_of_le_of_ne hI.2 h1⟩
    rw [(hθ hxo).deriv]
    exact hM θ hI (a θ)

end F9

open GaussProcSparsify.Optimal in
theorem solution {N : ℕ} (F : ℝ × Vec N → Vec N)
    (hF : ContinuousOn F (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (hbdd : ∃ M : ℝ, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ x : Vec N, ‖F (θ, x)‖ ≤ M) :
    (∀ a₀ : Vec N, ∃ a : ℝ → Vec N, IsODESolution F a₀ a) ∧
    (∀ (M : ℝ), (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ x : Vec N, ‖F (θ, x)‖ ≤ M) →
      ∀ (a₀ : Vec N) (a : ℝ → Vec N), IsODESolution F a₀ a →
        (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ θ' ∈ Set.Icc (0 : ℝ) 1,
          ‖a θ - a θ'‖ ≤ M * |θ - θ'|) ∧
        (∀ᵐ θ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ‖deriv a θ‖ ≤ M)) := by
  obtain ⟨M, hM⟩ := hbdd
  exact ⟨fun a₀ => F9.F9_exists F a₀ hM hF, fun M' hM' a₀ a ha => F9.F9_part2 F M' hM' a₀ a ha⟩
