-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_1_rational_piecewise_affine_approximation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:48:37.419578+00:00
-- url     : https://prove2.me/submissions/633d16da-f349-486e-8942-7f9accf367f9

import Mathlib

theorem solution (M : ℝ) (hM : 0 < M) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc 0 M)) (hmono : MonotoneOn f (Set.Icc 0 M)) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ (n : ℕ) (h : ℚ) (g : ℝ → ℝ), 0 < n ∧ 0 < h ∧ M ≤ n * (h : ℝ) ∧ Continuous g ∧
      StrictMono g ∧
      (∀ j < n, ∃ a b : ℚ, 0 < a ∧
        ∀ x ∈ Set.Icc ((j : ℝ) * h) (((j : ℝ) + 1) * h), g x = (a : ℝ) * x + b) ∧
      (∃ a b : ℚ, 0 < a ∧ ∀ x, (n : ℝ) * h ≤ x → g x = (a : ℝ) * x + b) ∧
      ((∀ x ∈ Set.Icc 0 M, 0 ≤ f x) → ∀ x, 0 ≤ x → 0 ≤ g x) ∧
      ∀ x ∈ Set.Icc 0 M, |f x - g x| ≤ ε := by
  -- clamp `f` to a monotone continuous function on `ℝ`
  set cl : ℝ → ℝ := fun x => max 0 (min x M) with hcl
  have hclmem : ∀ x, cl x ∈ Set.Icc 0 M :=
    fun x => ⟨le_max_left _ _, max_le hM.le (min_le_right _ _)⟩
  have hclmono : Monotone cl := fun x y hxy => max_le_max le_rfl (min_le_min hxy le_rfl)
  set F : ℝ → ℝ := fun x => f (cl x) with hF
  have hFc : Continuous F := hf.comp_continuous (by fun_prop) hclmem
  have hFm : Monotone F := fun x y hxy => hmono (hclmem x) (hclmem y) (hclmono hxy)
  have hFeq : ∀ x ∈ Set.Icc 0 M, F x = f x := by
    intro x hx
    simp only [hF, hcl, min_eq_left hx.2, max_eq_right hx.1]
  -- uniform continuity on `[0, M + 2]`
  have huc : UniformContinuousOn F (Set.Icc 0 (M + 2)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hFc.continuousOn
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 4) (by linarith)
  obtain ⟨h, hh0, hhlt⟩ := exists_rat_btwn (lt_min hδ one_pos)
  have hhpos : (0 : ℝ) < h := hh0
  have hhδ : (h : ℝ) < δ := hhlt.trans_le (min_le_left _ _)
  have hh1 : (h : ℝ) < 1 := hhlt.trans_le (min_le_right _ _)
  have hhQ : (0 : ℚ) < h := by exact_mod_cast hhpos
  set n : ℕ := ⌈M / h⌉₊ + 1 with hn
  have hnpos : 0 < n := Nat.succ_pos _
  have hnh : M ≤ n * (h : ℝ) := by
    have h1 : M / h ≤ ⌈M / h⌉₊ := Nat.le_ceil _
    rw [div_le_iff₀ hhpos] at h1
    have : (n : ℝ) = ⌈M / h⌉₊ + 1 := by simp [hn]
    rw [this]; nlinarith
  have hnh2 : (n : ℝ) * h ≤ M + 2 := by
    have h1 : (⌈M / h⌉₊ : ℝ) < M / h + 1 := Nat.ceil_lt_add_one (div_nonneg hM.le hhpos.le)
    have : (n : ℝ) = ⌈M / h⌉₊ + 1 := by simp [hn]
    rw [this]
    have h2 : (⌈M / h⌉₊ : ℝ) * h < (M / h + 1) * h := mul_lt_mul_of_pos_right h1 hhpos
    rw [add_mul, div_mul_cancel₀ _ hhpos.ne'] at h2
    nlinarith
  set s : ℕ → ℝ := fun k => (k : ℝ) * h with hs
  have hsmono : StrictMono s := fun a b hab => by
    simp only [hs]; exact mul_lt_mul_of_pos_right (by exact_mod_cast hab) hhpos
  have hssucc : ∀ k, s (k + 1) = s k + h := by intro k; simp only [hs]; push_cast; ring
  have hsmem : ∀ k ≤ n, s k ∈ Set.Icc 0 (M + 2) := by
    intro k hk
    refine ⟨by simp only [hs]; positivity, ?_⟩
    exact (hsmono.monotone hk).trans hnh2
  -- rational values at the nodes
  obtain ⟨N, hN⟩ := exists_nat_gt (8 / ε)
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hNε : 1 / (N : ℝ) < ε / 8 := by
    rw [div_lt_iff₀ hNpos]; rw [div_lt_iff₀ hε] at hN; linarith
  set q : ℕ → ℚ := fun k => (⌈F (s k) * N⌉ : ℚ) / N with hq
  have hqcast : ∀ k, ((q k : ℚ) : ℝ) = (⌈F (s k) * N⌉ : ℝ) / N := by
    intro k; simp only [hq]; push_cast; ring
  have hqlo : ∀ k, F (s k) ≤ q k := by
    intro k; rw [hqcast, le_div_iff₀ hNpos]; exact Int.le_ceil _
  have hqhi : ∀ k, (q k : ℝ) < F (s k) + 1 / N := by
    intro k; rw [hqcast, div_lt_iff₀ hNpos, add_mul, div_mul_cancel₀ _ hNpos.ne']
    exact Int.ceil_lt_add_one _
  have hqmono : ∀ k, (q k : ℝ) ≤ q (k + 1) := by
    intro k
    rw [hqcast, hqcast]
    apply div_le_div_of_nonneg_right _ hNpos.le
    exact_mod_cast Int.ceil_mono (mul_le_mul_of_nonneg_right
      (hFm (hsmono.monotone (Nat.le_succ k))) hNpos.le)
  -- the slope of the extra linear term
  obtain ⟨η, hη0, hηlt⟩ := exists_rat_btwn (show (0 : ℝ) < ε / (4 * (M + 2)) by positivity)
  have hηpos : (0 : ℝ) < η := hη0
  have hηQ : (0 : ℚ) < η := by exact_mod_cast hηpos
  have hηM : (η : ℝ) * (M + 2) ≤ ε / 4 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (M + 2))).1 hηlt
    nlinarith
  set Δ : ℕ → ℝ := fun k => (q (k + 1) : ℝ) - q k with hΔ
  have hΔnn : ∀ k, 0 ≤ Δ k := fun k => by simp only [hΔ]; linarith [hqmono k]
  set ramp : ℕ → ℝ → ℝ := fun k x => max 0 (min 1 ((x - s k) / h)) with hramp
  set g : ℝ → ℝ := fun x => (q 0 : ℝ) + ∑ k ∈ Finset.range n, Δ k * ramp k x + η * x with hg
  have ramp_one : ∀ k x, s (k + 1) ≤ x → ramp k x = 1 := by
    intro k x hx
    have : 1 ≤ (x - s k) / h := by rw [le_div_iff₀ hhpos]; linarith [hssucc k]
    simp only [hramp, min_eq_left this]; norm_num
  have ramp_zero : ∀ k x, x ≤ s k → ramp k x = 0 := by
    intro k x hx
    have : (x - s k) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hhpos.le
    simp only [hramp]
    exact max_eq_left ((min_le_right _ _).trans this)
  have ramp_mid : ∀ k x, x ∈ Set.Icc (s k) (s (k + 1)) → ramp k x = (x - s k) / h := by
    intro k x hx
    have h0 : 0 ≤ (x - s k) / h := div_nonneg (by linarith [hx.1]) hhpos.le
    have h1 : (x - s k) / h ≤ 1 := by rw [div_le_iff₀ hhpos]; linarith [hx.2, hssucc k]
    simp only [hramp, min_eq_right h1, max_eq_right h0]
  have ramp_nn : ∀ k x, 0 ≤ ramp k x := fun k x => le_max_left _ _
  have cell : ∀ j < n, ∀ x ∈ Set.Icc (s j) (s (j + 1)),
      g x = q j + Δ j * ((x - s j) / h) + η * x := by
    intro j hj x hx
    have hsplit : ∑ k ∈ Finset.range n, Δ k * ramp k x =
        ∑ k ∈ Finset.range j, Δ k * ramp k x + Δ j * ramp j x +
          ∑ k ∈ Finset.Ico (j + 1) n, Δ k * ramp k x := by
      rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le j) hj.le,
        Finset.sum_eq_sum_Ico_succ_bot hj, ← Finset.range_eq_Ico]
      ring
    have hA : ∑ k ∈ Finset.range j, Δ k * ramp k x = (q j : ℝ) - q 0 := by
      rw [← Finset.sum_range_sub (fun k => (q k : ℝ))]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [ramp_one k x ((hsmono.monotone (Nat.succ_le_of_lt hk)).trans hx.1), mul_one]
    have hB : ∑ k ∈ Finset.Ico (j + 1) n, Δ k * ramp k x = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      rw [ramp_zero k x (hx.2.trans (hsmono.monotone hk.1)), mul_zero]
    simp only [hg]
    rw [hsplit, hA, hB, ramp_mid j x hx]
    ring
  have tail : ∀ x, s n ≤ x → g x = q n + η * x := by
    intro x hx
    simp only [hg]
    have : ∑ k ∈ Finset.range n, Δ k * ramp k x = (q n : ℝ) - q 0 := by
      rw [← Finset.sum_range_sub (fun k => (q k : ℝ))]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [ramp_one k x ((hsmono.monotone (Nat.succ_le_of_lt hk)).trans hx), mul_one]
    rw [this]; ring
  have incell : ∀ x, 0 ≤ x → x < s n → ∃ j < n, x ∈ Set.Icc (s j) (s (j + 1)) := by
    intro x hx0 hxn
    refine ⟨⌊x / h⌋₊, ?_, ?_, ?_⟩
    · have : x / h < n := by
        rw [div_lt_iff₀ hhpos]; simpa [hs] using hxn
      exact_mod_cast (Nat.floor_lt (div_nonneg hx0 hhpos.le)).2 this
    · simp only [hs]
      have := Nat.floor_le (div_nonneg hx0 hhpos.le)
      rwa [le_div_iff₀ hhpos] at this
    · simp only [hs]
      have := Nat.lt_floor_add_one (x / h)
      rw [div_lt_iff₀ hhpos] at this
      push_cast; linarith
  refine ⟨n, h, g, hnpos, hhQ, hnh, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hg, hramp]; fun_prop
  · have hmon : Monotone fun x => ∑ k ∈ Finset.range n, Δ k * ramp k x := by
      intro x y hxy
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hΔnn k)
      simp only [hramp]
      exact max_le_max le_rfl (min_le_min le_rfl
        (div_le_div_of_nonneg_right (by linarith) hhpos.le))
    intro x y hxy
    simp only [hg]
    have := hmon hxy.le
    have : (η : ℝ) * x < η * y := mul_lt_mul_of_pos_left hxy hηpos
    simp only at *
    linarith
  · intro j hj
    refine ⟨(q (j + 1) - q j) / h + η, q j - (q (j + 1) - q j) * j, ?_, fun x hx => ?_⟩
    · have : (0 : ℚ) ≤ q (j + 1) - q j := by
        have := hqmono j; rw [sub_nonneg]; exact_mod_cast this
      positivity
    · have hx' : x ∈ Set.Icc (s j) (s (j + 1)) := by
        simp only [hs]; push_cast; exact hx
      rw [cell j hj x hx']
      simp only [hΔ, hs]
      push_cast
      field_simp
      ring
  · refine ⟨η, q n, hηQ, fun x hx => ?_⟩
    rw [tail x (by simpa [hs] using hx)]; ring
  · intro hfnn x hx
    have hq0 : (0 : ℝ) ≤ q 0 := (hFeq _ (hclmem 0) ▸ hfnn _ (hclmem 0)).trans (by
      have := hqlo 0
      simp only [hs, CharP.cast_eq_zero, zero_mul] at this ⊢
      have hcl0 : cl 0 = 0 := by simp [hcl, hM.le]
      simpa [hF, hcl0] using this)
    simp only [hg]
    have : 0 ≤ ∑ k ∈ Finset.range n, Δ k * ramp k x :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hΔnn k) (ramp_nn k x)
    have : 0 ≤ (η : ℝ) * x := mul_nonneg hηpos.le hx
    linarith
  · intro x hx
    have hxn : x ≤ s n := hx.2.trans (by simpa [hs] using hnh)
    -- locate a cell (the right end `s n` lies in the last cell)
    obtain ⟨j, hj, hxj⟩ : ∃ j < n, x ∈ Set.Icc (s j) (s (j + 1)) := by
      rcases hxn.lt_or_eq with hlt | heq
      · exact incell x hx.1 hlt
      · refine ⟨n - 1, by omega, ?_, ?_⟩
        · rw [heq]; exact hsmono.monotone (Nat.sub_le n 1)
        · rw [Nat.sub_add_cancel hnpos, heq]
    rw [cell j hj x hxj]
    have hsj := hsmem j hj.le
    have hsj1 := hsmem (j + 1) hj
    have hfx : F x = f x := hFeq x hx
    have hfl : F (s j) ≤ f x := hfx ▸ hFm hxj.1
    have hfu : f x ≤ F (s (j + 1)) := hfx ▸ hFm hxj.2
    have hosc : F (s (j + 1)) - F (s j) ≤ ε / 4 := by
      have hd : dist (s (j + 1)) (s j) < δ := by
        rw [Real.dist_eq, hssucc, add_sub_cancel_left, abs_of_pos hhpos]; exact hhδ
      have := hδf _ hsj1 _ hsj hd
      rw [Real.dist_eq] at this
      exact (le_abs_self _).trans this.le
    have ht0 : 0 ≤ (x - s j) / h := div_nonneg (by linarith [hxj.1]) hhpos.le
    have ht1 : (x - s j) / h ≤ 1 := by rw [div_le_iff₀ hhpos]; linarith [hxj.2, hssucc j]
    have hqj := hqlo j
    have hqj' := hqhi j
    have hqj1 := hqlo (j + 1)
    have hqj1' := hqhi (j + 1)
    have hΔj : Δ j = (q (j + 1) : ℝ) - q j := rfl
    have hΔ0 := hΔnn j
    have hm1 : Δ j * ((x - s j) / h) ≤ Δ j := by nlinarith
    have hm0 : 0 ≤ Δ j * ((x - s j) / h) := mul_nonneg hΔ0 ht0
    have hηx : (η : ℝ) * x ≤ ε / 4 := by
      refine le_trans (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hηpos.le) hηM
    have hηx0 : 0 ≤ (η : ℝ) * x := mul_nonneg hηpos.le hx.1
    rw [abs_le]
    constructor <;> linarith
