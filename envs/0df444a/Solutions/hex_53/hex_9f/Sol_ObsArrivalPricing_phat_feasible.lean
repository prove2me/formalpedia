-- Prove2me | solution 1 for ObsArrivalPricing.phat_feasible
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T23:05:59.424869+00:00
-- url     : https://prove2.me/submissions/2294926e-27d4-42ce-89cf-5a2e17950c6c

import Mathlib
import Definitions.hex_02.hex_4d.Def_ObsArrivalPricing_PeriodicPolicy

open MeasureTheory Set Filter Topology
open scoped ENNReal

open ObsArrivalPricing

private lemma phase_eq_toIocMod {T : ℝ} (hT : 0 < T) (t : ℝ) :
    phase T t = toIocMod (mul_pos two_pos hT) 0 t := by
  simp [phase, hT]

private lemma phase_mem_Ioc {T : ℝ} (hT : 0 < T) (t : ℝ) :
    phase T t ∈ Ioc 0 (2 * T) := by
  rw [phase_eq_toIocMod hT]
  simpa [zero_add] using toIocMod_mem_Ioc (mul_pos two_pos hT) 0 t

private lemma phase_add_zsmul {T : ℝ} (hT : 0 < T) (x : ℝ) (n : ℤ) :
    phase T (x + n • (2 * T)) = phase T x := by
  simp only [phase_eq_toIocMod hT, toIocMod_add_zsmul]

private lemma phase_of_mem_Ioc {T : ℝ} (hT : 0 < T) {x : ℝ} (hx : x ∈ Ioc 0 (2 * T)) :
    phase T x = x := by
  have hp : 0 < 2 * T := mul_pos two_pos hT
  rw [phase_eq_toIocMod hT]
  have hm := toIocMod_mem_Ioc hp 0 x
  simp only [zero_add] at hm
  have heq := toIocMod_add_toIocDiv_zsmul hp 0 x
  simp only [zsmul_eq_mul] at heq
  set d : ℤ := toIocDiv hp 0 x
  have hd_lt : (d : ℝ) < 1 := by
    have : (d : ℝ) * (2 * T) < 1 * (2 * T) := by linarith [hm.1, hx.2]
    exact lt_of_mul_lt_mul_right this hp.le
  have hd_gt : (-1 : ℝ) < (d : ℝ) := by
    have : (-1 : ℝ) * (2 * T) < (d : ℝ) * (2 * T) := by linarith [hm.2, hx.1]
    exact lt_of_mul_lt_mul_right this hp.le
  have hd0 : d = 0 := by
    have h1 : d < 1 := by exact_mod_cast hd_lt
    have h2 : -1 < d := by exact_mod_cast hd_gt
    omega
  simp only [hd0, Int.cast_zero, zero_mul, add_zero] at heq
  exact heq

private lemma phat_eq_on_local {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ∃ n : ℤ, t = phase T t + n * (2 * T) := by
  have hp : 0 < 2 * T := mul_pos two_pos hT
  refine ⟨toIocDiv hp 0 t, ?_⟩
  rw [phase_eq_toIocMod hT]
  have h := toIocMod_add_toIocDiv_zsmul hp 0 t
  simp only [zsmul_eq_mul] at h
  linarith

private lemma phat_near_T {p : ℝ → ℝ} {T : ℝ} (hT : 0 < T) {t : ℝ} (hs : phase T t = T) :
    ∀ u ∈ Ioo (t - T) (t + T), phat p T u = p (max (u - t) 0) := by
  obtain ⟨n, hn⟩ := phat_eq_on_local hT t
  rw [hs] at hn
  intro u hu
  have hmem : u - n * (2 * T) ∈ Ioc 0 (2 * T) := by
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hph : phase T u = T + (u - t) := by
    have hu_eq : u = (u - n * (2 * T)) + n • (2 * T) := by
      simp only [zsmul_eq_mul]; ring
    rw [hu_eq, phase_add_zsmul hT, phase_of_mem_Ioc hT hmem]
    linarith
  by_cases hut : u ≤ t
  · have hle : phase T u ≤ T := by linarith
    have hmax : max (u - t) 0 = 0 := max_eq_right (by linarith)
    simp [phat, hle, hmax]
  · push Not at hut
    have hgt : ¬ phase T u ≤ T := by linarith
    have hlt : phase T u < 2 * T := by linarith [hu.2]
    have hmax : max (u - t) 0 = u - t := max_eq_left (by linarith)
    have hsub : phase T u - T = u - t := by linarith
    simp [phat, hgt, hlt, hmax, hsub]

private lemma phat_lowerSemicontinuous {vbar T : ℝ} (hT : 0 < T) {p : ℝ → ℝ}
    (hp : IsAdmissible vbar p) : LowerSemicontinuous (phat p T) := by
  intro t y hy
  set s := phase T t
  have hs_mem : s ∈ Ioc 0 (2 * T) := phase_mem_Ioc hT t
  obtain ⟨n, hn⟩ := phat_eq_on_local hT t
  rcases lt_trichotomy s T with hs_lt | hs_eq | hs_gt
  · have hph_val : phat p T t = p 0 := by simp [phat, s, hs_lt.le]
    rw [hph_val] at hy
    set δ := min s (T - s)
    have hδ : 0 < δ := lt_min hs_mem.1 (by linarith)
    filter_upwards [Ioo_mem_nhds (by linarith : t - δ < t) (by linarith : t < t + δ)] with u hu
    have hδ1 : δ ≤ s := min_le_left _ _
    have hδ2 : δ ≤ T - s := min_le_right _ _
    have hmem : u - n * (2 * T) ∈ Ioc 0 (2 * T) :=
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hph_u : phase T u = u - n * (2 * T) := by
      have hu_eq : u = (u - n * (2 * T)) + n • (2 * T) := by simp [zsmul_eq_mul]
      rw [hu_eq, phase_add_zsmul hT, phase_of_mem_Ioc hT hmem]
      linarith
    have hle : phase T u ≤ T := by linarith [hu.2]
    simpa [phat, hle] using hy
  · have hph_val : phat p T t = p 0 := by simp [phat, s, hs_eq]
    rw [hph_val] at hy
    have hlsc := hp.1 0 (mem_Ici.mpr (le_refl 0)) y hy
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlsc
    obtain ⟨δ₁, hδ₁, hball⟩ := hlsc
    set δ := min δ₁ T
    have hδ : 0 < δ := lt_min hδ₁ hT
    filter_upwards [Ioo_mem_nhds (by linarith : t - δ < t) (by linarith : t < t + δ)] with u hu
    have hu_Ioo : u ∈ Ioo (t - T) (t + T) :=
      ⟨by linarith [hu.1, min_le_right δ₁ T], by linarith [hu.2, min_le_right δ₁ T]⟩
    rw [phat_near_T hT hs_eq u hu_Ioo]
    have hdist : dist (max (u - t) 0) 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _)]
      have : max (u - t) 0 < δ := max_lt (by linarith [hu.2]) hδ
      exact lt_of_lt_of_le this (min_le_left _ _)
    exact hball hdist (mem_Ici.mpr (le_max_right _ _))
  · rcases lt_or_eq_of_le hs_mem.2 with hs_lt2 | hs_eq2
    · have hph_val : phat p T t = p (s - T) := by
        simp [phat, s, not_le_of_gt hs_gt, hs_lt2]
      rw [hph_val] at hy
      have hlsc := hp.1 (s - T) (mem_Ici.mpr (by linarith)) y hy
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlsc
      obtain ⟨δ₁, hδ₁, hball⟩ := hlsc
      set δ := min δ₁ (min (s - T) (2 * T - s))
      have hδ : 0 < δ := lt_min hδ₁ (lt_min (by linarith) (by linarith))
      filter_upwards [Ioo_mem_nhds (by linarith : t - δ < t) (by linarith : t < t + δ)] with u hu
      have hδ1 : δ ≤ δ₁ := min_le_left _ _
      have hδ2 : δ ≤ s - T := le_trans (min_le_right _ _) (min_le_left _ _)
      have hδ3 : δ ≤ 2 * T - s := le_trans (min_le_right _ _) (min_le_right _ _)
      have hmem : u - n * (2 * T) ∈ Ioc 0 (2 * T) :=
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hph_u : phase T u = s + (u - t) := by
        have hu_eq : u = (u - n * (2 * T)) + n • (2 * T) := by simp [zsmul_eq_mul]
        rw [hu_eq, phase_add_zsmul hT, phase_of_mem_Ioc hT hmem]
        linarith
      have hgt : ¬ phase T u ≤ T := by linarith [hu.1]
      have hlt2 : phase T u < 2 * T := by linarith [hu.2]
      rw [phat, if_neg hgt, if_pos hlt2]
      have hdist : dist (phase T u - T) (s - T) < δ₁ := by
        rw [Real.dist_eq]
        have : phase T u - T - (s - T) = u - t := by linarith
        rw [this, abs_lt]
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact hball hdist (mem_Ici.mpr (by linarith [hu.1]))
    · have hph_val : phat p T t = min (p 0) (p T) := by
        simp [phat, s, hs_eq2, not_le_of_gt (by linarith : T < 2 * T)]
      rw [hph_val] at hy
      have hy0 : y < p 0 := lt_of_lt_of_le hy (min_le_left _ _)
      have hyT : y < p T := lt_of_lt_of_le hy (min_le_right _ _)
      have hlsc := hp.1 T (mem_Ici.mpr hT.le) y hyT
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlsc
      obtain ⟨δ₁, hδ₁, hball⟩ := hlsc
      set δ := min δ₁ T
      have hδ : 0 < δ := lt_min hδ₁ hT
      filter_upwards [Ioo_mem_nhds (by linarith : t - δ < t) (by linarith : t < t + δ)] with u hu
      have hδ1 : δ ≤ δ₁ := min_le_left _ _
      have hδ2 : δ ≤ T := min_le_right _ _
      rcases lt_trichotomy u t with hut | rfl | htu
      · have hmem : u - n * (2 * T) ∈ Ioc 0 (2 * T) :=
          ⟨by linarith [hu.1], by linarith⟩
        have hph_u : phase T u = 2 * T + (u - t) := by
          have hu_eq : u = (u - n * (2 * T)) + n • (2 * T) := by simp [zsmul_eq_mul]
          rw [hu_eq, phase_add_zsmul hT, phase_of_mem_Ioc hT hmem]
          linarith
        have hgt : ¬ phase T u ≤ T := by linarith [hu.1]
        have hlt2 : phase T u < 2 * T := by linarith
        rw [phat, if_neg hgt, if_pos hlt2]
        have hdist : dist (phase T u - T) T < δ₁ := by
          rw [Real.dist_eq]
          have : phase T u - T - T = u - t := by linarith
          rw [this, abs_lt]
          exact ⟨by linarith [hu.1], by linarith⟩
        exact hball hdist (mem_Ici.mpr (by linarith [hu.1]))
      · rw [hph_val]
        exact hy
      · have hmem : u - (n + 1 : ℤ) * (2 * T) ∈ Ioc 0 (2 * T) := by
          simp only [Int.cast_add, Int.cast_one]
          exact ⟨by linarith, by linarith [hu.2]⟩
        have hph_u : phase T u = u - t := by
          have hu_eq : u = (u - (n + 1 : ℤ) * (2 * T)) + (n + 1 : ℤ) • (2 * T) := by
            simp [zsmul_eq_mul]
          rw [hu_eq, phase_add_zsmul hT, phase_of_mem_Ioc hT hmem]
          simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one]
          linarith
        have hle : phase T u ≤ T := by linarith [hu.2]
        simpa [phat, hle] using hy0

private lemma phat_bounds {vbar T : ℝ} (hT : 0 < T) {p : ℝ → ℝ}
    (hp : IsAdmissible vbar p) (t : ℝ) : 0 ≤ phat p T t ∧ phat p T t ≤ vbar := by
  unfold phat
  split_ifs with h1 h2
  · exact hp.2.1 0 (le_refl 0)
  · exact hp.2.1 (phase T t - T) (by linarith)
  · have h0 := hp.2.1 0 (le_refl 0)
    have hT' := hp.2.1 T hT.le
    exact ⟨le_min h0.1 hT'.1, le_trans (min_le_left _ _) h0.2⟩

private lemma twice_diff_congr_nhds {f g : ℝ → ℝ} {t : ℝ} (hfg : f =ᶠ[𝓝 t] g)
    (hg : ∃ N ∈ 𝓝 t, DifferentiableOn ℝ g N ∧ DifferentiableAt ℝ (deriv g) t) :
    ∃ N ∈ 𝓝 t, DifferentiableOn ℝ f N ∧ DifferentiableAt ℝ (deriv f) t := by
  obtain ⟨N₁, hN₁, hg_diff, hg_d2⟩ := hg
  have hmem : {x | f x = g x} ∩ N₁ ∈ 𝓝 t := inter_mem hfg hN₁
  obtain ⟨U, hU_sub, hU_open, htU⟩ := mem_nhds_iff.mp hmem
  refine ⟨U, hU_open.mem_nhds htU, ?_, ?_⟩
  · exact (hg_diff.mono (fun x hx => (hU_sub hx).2)).congr (fun x hx => (hU_sub hx).1)
  · have hderiv_eq : deriv f =ᶠ[𝓝 t] deriv g := by
      filter_upwards [hU_open.mem_nhds htU] with x hx
      have hloc : f =ᶠ[𝓝 x] g := Filter.mem_of_superset (hU_open.mem_nhds hx) (fun y hy => (hU_sub hy).1)
      exact hloc.deriv_eq
    exact hg_d2.congr_of_eventuallyEq hderiv_eq

private lemma twice_diff_comp_add {f : ℝ → ℝ} {t c : ℝ}
    (hf : ∃ N ∈ 𝓝 (t + c), DifferentiableOn ℝ f N ∧ DifferentiableAt ℝ (deriv f) (t + c)) :
    ∃ N ∈ 𝓝 t, DifferentiableOn ℝ (fun x => f (x + c)) N ∧
      DifferentiableAt ℝ (deriv (fun x => f (x + c))) t := by
  obtain ⟨N₁, hN₁, hf_diff, hf_d2⟩ := hf
  have hpre : (fun x => x + c) ⁻¹' N₁ ∈ 𝓝 t :=
    (continuous_add_const c).continuousAt.preimage_mem_nhds hN₁
  obtain ⟨U, hU_sub, hU_open, htU⟩ := mem_nhds_iff.mp hpre
  refine ⟨U, hU_open.mem_nhds htU, ?_, ?_⟩
  · intro x hx
    exact (hf_diff (x + c) (mem_preimage.mp (hU_sub hx))).comp x
      (differentiableWithinAt_id.add_const c) (fun y hy => mem_preimage.mp (hU_sub hy))
  · have hderiv : deriv (fun x => f (x + c)) = fun x => deriv f (x + c) := by
      ext x
      exact deriv_comp_add_const f c x
    rw [hderiv]
    exact hf_d2.comp t (differentiableAt_id.add_const c)

private lemma phat_twice_diff_ae {vbar T : ℝ} (hT : 0 < T) {p : ℝ → ℝ}
    (hp : IsAdmissible vbar p) :
    ∀ᵐ u ∂volume,
      ∃ N ∈ 𝓝 u, DifferentiableOn ℝ (phat p T) N ∧ DifferentiableAt ℝ (deriv (phat p T)) u := by
  let P : ℝ → Prop := fun x =>
    ∃ N ∈ 𝓝 x, DifferentiableOn ℝ p N ∧ DifferentiableAt ℝ (deriv p) x
  let E : Set ℝ := {x ∈ Ioi (0 : ℝ) | ¬ P x}
  have hE_null : volume E = 0 := by
    have h := hp.2.2
    rw [ae_restrict_iff' measurableSet_Ioi] at h
    rw [ae_iff] at h
    have hsub : E ⊆ {x | ¬ (x ∈ Ioi (0 : ℝ) → P x)} := by
      intro x hx h
      exact hx.2 (h hx.1)
    exact measure_mono_null hsub h
  let Bad : Set ℝ :=
    (⋃ k : ℤ, {(k : ℝ) * T}) ∪ ⋃ n : ℤ, (fun u : ℝ => u + -((2 * n + 1 : ℤ) * T)) ⁻¹' E
  have hBad_null : volume Bad = 0 := by
    refine measure_union_null (measure_iUnion_null fun k => measure_singleton _) ?_
    refine measure_iUnion_null fun n => ?_
    rw [measure_preimage_add_right]
    exact hE_null
  have hBad_ae : ∀ᵐ u ∂volume, u ∉ Bad := by
    rw [ae_iff]
    simpa using hBad_null
  filter_upwards [hBad_ae] with u hu
  set s := phase T u
  have hs_mem : s ∈ Ioc 0 (2 * T) := phase_mem_Ioc hT u
  obtain ⟨n, hn⟩ := phat_eq_on_local hT u
  have hs_ne_T : s ≠ T := by
    intro hEq
    apply hu
    left
    refine mem_iUnion.mpr ⟨2 * n + 1, ?_⟩
    simp only [mem_singleton_iff, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
    linarith
  have hs_ne_2T : s ≠ 2 * T := by
    intro hEq
    apply hu
    left
    refine mem_iUnion.mpr ⟨2 * n + 2, ?_⟩
    simp only [mem_singleton_iff, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    linarith
  rcases lt_or_gt_of_ne hs_ne_T with hs_lt | hs_gt
  · have hloc : phat p T =ᶠ[𝓝 u] fun _ => p 0 := by
      set δ := min s (T - s)
      have hδ : 0 < δ := lt_min hs_mem.1 (by linarith)
      filter_upwards [Ioo_mem_nhds (by linarith : u - δ < u) (by linarith : u < u + δ)] with x hx
      have hδ1 : δ ≤ s := min_le_left _ _
      have hδ2 : δ ≤ T - s := min_le_right _ _
      have hmem : x - n * (2 * T) ∈ Ioc 0 (2 * T) :=
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hph_x : phase T x = x - n * (2 * T) := by
        have hx_eq : x = (x - n * (2 * T)) + n • (2 * T) := by simp [zsmul_eq_mul]
        rw [hx_eq, phase_add_zsmul hT, phase_of_mem_Ioc hT hmem]
        simp [zsmul_eq_mul]
      have hle : phase T x ≤ T := by linarith [hx.2]
      simp [phat, hle]
    refine twice_diff_congr_nhds hloc ⟨univ, univ_mem, differentiableOn_const (p 0), ?_⟩
    have hderiv : deriv (fun _ : ℝ => p 0) = fun _ => 0 := by ext x; exact deriv_const x (p 0)
    rw [hderiv]
    exact differentiableAt_const 0
  · have hs_lt2 : s < 2 * T := lt_of_le_of_ne hs_mem.2 hs_ne_2T
    set c : ℝ := -((2 * n + 1 : ℤ) * T)
    have huc_pos : 0 < u + c := by
      simp only [c, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
      linarith
    have hP_uc : P (u + c) := by
      by_contra hnot
      apply hu
      right
      refine mem_iUnion.mpr ⟨n, ?_⟩
      exact ⟨huc_pos, hnot⟩
    have hloc : phat p T =ᶠ[𝓝 u] fun x => p (x + c) := by
      set δ := min (s - T) (2 * T - s)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      filter_upwards [Ioo_mem_nhds (by linarith : u - δ < u) (by linarith : u < u + δ)] with x hx
      have hδ1 : δ ≤ s - T := min_le_left _ _
      have hδ2 : δ ≤ 2 * T - s := min_le_right _ _
      have hmem : x - n * (2 * T) ∈ Ioc 0 (2 * T) :=
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hph_x : phase T x = x - n * (2 * T) := by
        have hx_eq : x = (x - n * (2 * T)) + n • (2 * T) := by simp [zsmul_eq_mul]
        rw [hx_eq, phase_add_zsmul hT, phase_of_mem_Ioc hT hmem]
        simp [zsmul_eq_mul]
      have hgt : ¬ phase T x ≤ T := by linarith [hx.1]
      have hlt2 : phase T x < 2 * T := by linarith [hx.2]
      rw [phat, if_neg hgt, if_pos hlt2]
      congr 1
      simp only [c, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
      linarith
    exact twice_diff_congr_nhds hloc (twice_diff_comp_add hP_uc)

theorem solution {vbar T : ℝ} (hT : 0 < T) {p : ℝ → ℝ} (hp : IsAdmissible vbar p) :
    (∀ t0 : ℝ, 0 ≤ t0 → IsAdmissible vbar (shiftedPolicy p T t0)) ∧
      (ContinuousWithinAt p (Ici 0) 0 →
        ∀ k : ℕ, 1 ≤ k → ContinuousAt (phat p T) ((2 * k - 1) * T)) := by
  constructor
  · intro t0 _ht0
    refine ⟨?_, fun t _ => phat_bounds hT hp (t + t0), ?_⟩
    · intro t _ y hy
      have hlsc := phat_lowerSemicontinuous hT hp (t + t0) y hy
      exact ((continuous_add_const t0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually hlsc
    · have hae : ∀ᵐ t ∂volume,
          ∃ N ∈ 𝓝 (t + t0), DifferentiableOn ℝ (phat p T) N ∧
            DifferentiableAt ℝ (deriv (phat p T)) (t + t0) := by
        have h := phat_twice_diff_ae hT hp
        rw [ae_iff] at h ⊢
        have heq : {t : ℝ | ¬ (∃ N ∈ 𝓝 (t + t0), DifferentiableOn ℝ (phat p T) N ∧
            DifferentiableAt ℝ (deriv (phat p T)) (t + t0))} =
            (fun t => t + t0) ⁻¹' {u : ℝ | ¬ (∃ N ∈ 𝓝 u, DifferentiableOn ℝ (phat p T) N ∧
              DifferentiableAt ℝ (deriv (phat p T)) u)} := rfl
        rw [heq, measure_preimage_add_right]
        exact h
      refine ae_restrict_of_ae ?_
      filter_upwards [hae] with t ht
      exact twice_diff_comp_add ht
  · intro hcont k hk
    set t : ℝ := (2 * (k : ℝ) - 1) * T
    have hphase_t : phase T t = T := by
      have ht_eq : t = T + ((k : ℤ) - 1) • (2 * T) := by
        simp only [t, zsmul_eq_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one]
        ring
      rw [ht_eq, phase_add_zsmul hT, phase_of_mem_Ioc hT ⟨hT, by linarith⟩]
    have hloc : phat p T =ᶠ[𝓝 t] fun u => p (max (u - t) 0) := by
      filter_upwards [Ioo_mem_nhds (by linarith : t - T < t) (by linarith : t < t + T)] with u hu
      exact phat_near_T hT hphase_t u hu
    have hcont_rhs : ContinuousAt (fun u : ℝ => p (max (u - t) 0)) t := by
      have hmap : ContinuousAt (fun u : ℝ => max (u - t) 0) t := by fun_prop
      have hval : max (t - t) 0 = 0 := by simp
      have htend : Tendsto (fun u : ℝ => max (u - t) 0) (𝓝 t) (𝓝[Ici 0] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun u => mem_Ici.mpr (le_max_right _ _)⟩
        simpa [hval] using hmap.tendsto
      have hres : Tendsto (fun u : ℝ => p (max (u - t) 0)) (𝓝 t) (𝓝 (p 0)) :=
        hcont.tendsto.comp htend
      simpa [ContinuousAt, hval] using hres
    exact hcont_rhs.congr hloc.symm
