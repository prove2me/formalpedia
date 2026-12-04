-- Prove2me | solution 1 for ExactModKL.lemma_3_1_i
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-03T23:03:29.903436+00:00
-- url     : https://prove2.me/submissions/2356d4e1-957d-42d9-bc4b-0654dc23d1e6

import Mathlib
import Definitions.hex_e3.hex_e7.Def_ExactModKL_Ieta
import Definitions.hex_e8.hex_53.Def_ExactModKL_leftDeriv
import Definitions.hex_0f.hex_ae.Def_ExactModKL_PhiClass
import Theorems.hex_90.hex_f0.Thm_ExactModKL_lemma_3_1_ii

open scoped ENNReal
open MeasureTheory Filter Topology
open ExactModKL

private lemma mem_interior_Ieta {η : ℝ≥0∞} {s : ℝ} (hs : 0 < s) (hsη : ENNReal.ofReal s < η) :
    s ∈ interior (Ieta η) := by
  have hopen : IsOpen {x : ℝ | 0 < x ∧ ENNReal.ofReal x < η} :=
    isOpen_Ioi.inter (isOpen_lt ENNReal.continuous_ofReal continuous_const)
  have hsub : {x : ℝ | 0 < x ∧ ENNReal.ofReal x < η} ⊆ Ieta η :=
    fun x hx => ⟨hx.1.le, hx.2⟩
  exact interior_maximal hsub hopen ⟨hs, hsη⟩

private lemma leftDeriv_neg_eq {ϕ : ℝ → ℝ} {η : ℝ≥0∞} (hconc : ConcaveOn ℝ (Ieta η) ϕ)
    {x : ℝ} (hx : x ∈ interior (Ieta η)) :
    derivWithin (-ϕ) (Set.Iio x) x = -leftDeriv ϕ x := by
  have hd : HasDerivWithinAt (-ϕ) (derivWithin (-ϕ) (Set.Iio x) x) (Set.Iio x) x :=
    hconc.neg.hasDerivWithinAt_leftDeriv_of_mem_interior hx
  have hd' : HasDerivWithinAt ϕ (-derivWithin (-ϕ) (Set.Iio x) x) (Set.Iio x) x := by
    simpa using hd.neg
  have hEq : leftDeriv ϕ x = -derivWithin (-ϕ) (Set.Iio x) x :=
    hd'.derivWithin (uniqueDiffWithinAt_Iio x)
  linarith

private lemma leftDeriv_le_slope_of_concave {ϕ : ℝ → ℝ} {η : ℝ≥0∞}
    (hconc : ConcaveOn ℝ (Ieta η) ϕ) {a b : ℝ}
    (ha : a ∈ interior (Ieta η)) (hb : b ∈ interior (Ieta η)) (hab : a < b) :
    leftDeriv ϕ b ≤ (ϕ b - ϕ a) / (b - a) := by
  have h1 : slope (-ϕ) a b ≤ derivWithin (-ϕ) (Set.Iio b) b :=
    hconc.neg.slope_le_leftDeriv_of_mem_interior (interior_subset ha) hb hab
  rw [leftDeriv_neg_eq hconc hb] at h1
  rw [slope_def_field] at h1
  have h2 : (-ϕ b - -ϕ a) / (b - a) = -((ϕ b - ϕ a) / (b - a)) := by ring
  rw [Pi.neg_apply, Pi.neg_apply, h2] at h1
  linarith

private lemma slope_le_leftDeriv_of_concave {ϕ : ℝ → ℝ} {η : ℝ≥0∞}
    (hconc : ConcaveOn ℝ (Ieta η) ϕ) {a b : ℝ}
    (ha : a ∈ interior (Ieta η)) (hb : b ∈ interior (Ieta η)) (hab : a < b) :
    (ϕ b - ϕ a) / (b - a) ≤ leftDeriv ϕ a := by
  have h1 : derivWithin (-ϕ) (Set.Iio a) a ≤ derivWithin (-ϕ) (Set.Ioi a) a :=
    hconc.neg.leftDeriv_le_rightDeriv_of_mem_interior ha
  have h2 : derivWithin (-ϕ) (Set.Ioi a) a ≤ slope (-ϕ) a b :=
    hconc.neg.rightDeriv_le_slope_of_mem_interior ha (interior_subset hb) hab
  have h3 := h1.trans h2
  rw [leftDeriv_neg_eq hconc ha, slope_def_field] at h3
  have h4 : (-ϕ b - -ϕ a) / (b - a) = -((ϕ b - ϕ a) / (b - a)) := by ring
  rw [Pi.neg_apply, Pi.neg_apply, h4] at h3
  linarith

private lemma intervalIntegral_leftDeriv_eq_sub {η : ℝ≥0∞} (hη : 0 < η)
    {ϕ : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ieta η) ϕ) (hϕ : PhiClass η ϕ)
    {u t : ℝ} (hu : 0 < u) (hut : u < t) (htη : ENNReal.ofReal t < η) :
    ∫ s in u..t, leftDeriv ϕ s = ϕ t - ϕ u := by
  have hanti : AntitoneOn (leftDeriv ϕ) {s | 0 < s ∧ ENNReal.ofReal s < η} :=
    (ExactModKL.lemma_3_1_ii η hη ϕ hconc hϕ).1
  have hsub_ut : Set.uIcc u t ⊆ {s | 0 < s ∧ ENNReal.ofReal s < η} := by
    rw [Set.uIcc_of_le hut.le]
    intro s hs
    exact ⟨lt_of_lt_of_le hu hs.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2) htη⟩
  have hanti_ut : AntitoneOn (leftDeriv ϕ) (Set.uIcc u t) := hanti.mono hsub_ut
  have hint_ut : IntervalIntegrable (leftDeriv ϕ) volume u t :=
    hanti_ut.intervalIntegrable
  -- For every N ≥ 1, squeeze both the integral and (ϕ t - ϕ u) between lower and upper Riemann sums
  have hbound : ∀ N : ℕ, 0 < N →
      |(∫ s in u..t, leftDeriv ϕ s) - (ϕ t - ϕ u)| ≤
        ((t - u) / (N : ℝ)) * (leftDeriv ϕ u - leftDeriv ϕ t) := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    set δ : ℝ := (t - u) / (N : ℝ) with hδ_def
    have hδpos : 0 < δ := div_pos (sub_pos.mpr hut) hNpos
    set x : ℕ → ℝ := fun k => u + (k : ℝ) * δ with hx_def
    have hx0 : x 0 = u := by simp [x]
    have hxN : x N = t := by
      simp only [x, δ]
      field_simp
      ring
    have hx_step : ∀ k : ℕ, x (k + 1) - x k = δ := by
      intro k
      simp only [x, Nat.cast_add, Nat.cast_one]
      ring
    have hx_mem : ∀ k ≤ N, u ≤ x k ∧ x k ≤ t := by
      intro k hk
      constructor
      · simp only [x]
        have : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδpos.le
        linarith
      · have hk' : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
        calc x k = u + (k : ℝ) * δ := rfl
          _ ≤ u + (N : ℝ) * δ := by gcongr
          _ = x N := rfl
          _ = t := hxN
    have hx_int : ∀ k ≤ N, x k ∈ interior (Ieta η) := by
      intro k hk
      have hkm := hx_mem k hk
      exact mem_interior_Ieta (lt_of_lt_of_le hu hkm.1)
        (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hkm.2) htη)
    have h_step_phi : ∀ k ∈ Finset.range N,
        δ * leftDeriv ϕ (x (k + 1)) ≤ ϕ (x (k + 1)) - ϕ (x k) ∧
        ϕ (x (k + 1)) - ϕ (x k) ≤ δ * leftDeriv ϕ (x k) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hlt : x k < x (k + 1) := by linarith [hx_step k]
      have h1 := leftDeriv_le_slope_of_concave hconc (hx_int k hk.le) (hx_int (k + 1) hk) hlt
      have h2 := slope_le_leftDeriv_of_concave hconc (hx_int k hk.le) (hx_int (k + 1) hk) hlt
      rw [hx_step k, le_div_iff₀ hδpos] at h1
      rw [hx_step k, div_le_iff₀ hδpos] at h2
      exact ⟨by linarith, by linarith⟩
    have h_step_int : ∀ k ∈ Finset.range N,
        δ * leftDeriv ϕ (x (k + 1)) ≤ ∫ s in x k..x (k + 1), leftDeriv ϕ s ∧
        ∫ s in x k..x (k + 1), leftDeriv ϕ s ≤ δ * leftDeriv ϕ (x k) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hlt : x k < x (k + 1) := by linarith [hx_step k]
      have hsub_k : Set.Icc (x k) (x (k + 1)) ⊆ Set.uIcc u t := by
        rw [Set.uIcc_of_le hut.le]
        intro s hs
        exact ⟨(hx_mem k hk.le).1.trans hs.1, hs.2.trans (hx_mem (k + 1) hk).2⟩
      have hint_k : IntervalIntegrable (leftDeriv ϕ) volume (x k) (x (k + 1)) :=
        hint_ut.mono_set (by rwa [Set.uIcc_of_le hlt.le])
      constructor
      · have hle : ∫ _ in x k..x (k + 1), leftDeriv ϕ (x (k + 1)) ≤
            ∫ s in x k..x (k + 1), leftDeriv ϕ s :=
          intervalIntegral.integral_mono_on hlt.le intervalIntegrable_const hint_k fun s hs =>
            hanti_ut (hsub_k hs) (hsub_k ⟨hlt.le, le_rfl⟩) hs.2
        rw [intervalIntegral.integral_const, smul_eq_mul, hx_step k] at hle
        exact hle
      · have hle : ∫ s in x k..x (k + 1), leftDeriv ϕ s ≤
            ∫ _ in x k..x (k + 1), leftDeriv ϕ (x k) :=
          intervalIntegral.integral_mono_on hlt.le hint_k intervalIntegrable_const fun s hs =>
            hanti_ut (hsub_k ⟨le_rfl, hlt.le⟩) (hsub_k hs) hs.1
        rw [intervalIntegral.integral_const, smul_eq_mul, hx_step k] at hle
        exact hle
    have hsum_phi_lo : ∑ k ∈ Finset.range N, δ * leftDeriv ϕ (x (k + 1)) ≤ ϕ t - ϕ u := by
      have h := Finset.sum_le_sum fun k hk => (h_step_phi k hk).1
      rw [Finset.sum_range_sub (fun k => ϕ (x k)) N, hxN, hx0] at h
      exact h
    have hsum_phi_hi : ϕ t - ϕ u ≤ ∑ k ∈ Finset.range N, δ * leftDeriv ϕ (x k) := by
      have h := Finset.sum_le_sum fun k hk => (h_step_phi k hk).2
      rw [Finset.sum_range_sub (fun k => ϕ (x k)) N, hxN, hx0] at h
      exact h
    have hsum_int_eq : ∑ k ∈ Finset.range N, ∫ s in x k..x (k + 1), leftDeriv ϕ s =
        ∫ s in u..t, leftDeriv ϕ s := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (a := x) (f := leftDeriv ϕ)
        (μ := volume) (n := N) fun k hk => by
          have hlt : x k < x (k + 1) := by linarith [hx_step k]
          refine hint_ut.mono_set ?_
          rw [Set.uIcc_of_le hlt.le, Set.uIcc_of_le hut.le]
          intro s hs
          exact ⟨(hx_mem k hk.le).1.trans hs.1, hs.2.trans (hx_mem (k + 1) hk).2⟩
      rw [hx0, hxN] at h
      exact h
    have hsum_int_lo : ∑ k ∈ Finset.range N, δ * leftDeriv ϕ (x (k + 1)) ≤
        ∫ s in u..t, leftDeriv ϕ s := by
      rw [← hsum_int_eq]
      exact Finset.sum_le_sum fun k hk => (h_step_int k hk).1
    have hsum_int_hi : ∫ s in u..t, leftDeriv ϕ s ≤
        ∑ k ∈ Finset.range N, δ * leftDeriv ϕ (x k) := by
      rw [← hsum_int_eq]
      exact Finset.sum_le_sum fun k hk => (h_step_int k hk).2
    have hdiff : (∑ k ∈ Finset.range N, δ * leftDeriv ϕ (x k)) -
        (∑ k ∈ Finset.range N, δ * leftDeriv ϕ (x (k + 1))) =
        δ * (leftDeriv ϕ u - leftDeriv ϕ t) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun k => δ * leftDeriv ϕ (x k)) N,
        hx0, hxN, mul_sub]
    rw [abs_le]
    constructor <;> linarith
  -- Let N → ∞
  set d := |(∫ s in u..t, leftDeriv ϕ s) - (ϕ t - ϕ u)|
  have hd0 : d = 0 := by
    by_contra hdne
    have hdpos : 0 < d := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hdne)
    set C := (t - u) * (leftDeriv ϕ u - leftDeriv ϕ t)
    obtain ⟨N, hN⟩ := exists_nat_gt (C / d)
    have hN1 : 0 < N + 1 := Nat.succ_pos N
    have hle := hbound (N + 1) hN1
    have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hN1
    have hC_lt : C < ((N + 1 : ℕ) : ℝ) * d := by
      have hlt : C / d < ((N + 1 : ℕ) : ℝ) := lt_trans hN (by exact_mod_cast Nat.lt_succ_self N)
      rwa [div_lt_iff₀ hdpos] at hlt
    have hle' : ((N + 1 : ℕ) : ℝ) * d ≤ C := by
      have h1 : d ≤ C / ((N + 1 : ℕ) : ℝ) := by
        simpa only [d, C, div_mul_eq_mul_div] using hle
      rwa [le_div_iff₀ hN1pos, mul_comm] at h1
    linarith
  have := abs_eq_zero.mp hd0
  linarith

theorem solution (η : ℝ≥0∞) (hη : 0 < η) (ϕ : ℝ → ℝ) (hconc : ConcaveOn ℝ (Ieta η) ϕ)
    (hϕ : PhiClass η ϕ) (t : ℝ) (ht : 0 < t) (htη : ENNReal.ofReal t < η) :
    IntegrableOn (leftDeriv ϕ) (Set.Ioc 0 t) ∧
      ∫ s in Set.Ioc 0 t, leftDeriv ϕ s = ϕ t ∧
      Tendsto (fun u => ∫ s in u..t, leftDeriv ϕ s) (𝓝[>] 0) (𝓝 (ϕ t)) := by
  have h31ii := ExactModKL.lemma_3_1_ii η hη ϕ hconc hϕ
  have hanti : AntitoneOn (leftDeriv ϕ) {s | 0 < s ∧ ENNReal.ofReal s < η} := h31ii.1
  have hpos : ∀ s : ℝ, 0 < s → ENNReal.ofReal s < η → 0 < leftDeriv ϕ s := h31ii.2
  -- Part 3: improper integral limit as u → 0+
  have htend : Tendsto (fun u => ∫ s in u..t, leftDeriv ϕ s) (𝓝[>] 0) (𝓝 (ϕ t)) := by
    have hϕ_tend : Tendsto ϕ (𝓝[>] 0) (𝓝 0) := by
      have hcont : ContinuousWithinAt ϕ (Set.Ici 0) 0 := hϕ.2.2.1
      rw [ContinuousWithinAt, hϕ.2.1] at hcont
      exact hcont.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    have hsub_tend : Tendsto (fun u => ϕ t - ϕ u) (𝓝[>] 0) (𝓝 (ϕ t)) := by
      simpa using (tendsto_const_nhds.sub hϕ_tend)
    refine hsub_tend.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with u hu
    exact (intervalIntegral_leftDeriv_eq_sub hη hconc hϕ hu.1 hu.2 htη).symm
  -- Sequence u_n = t / (n + 2) tending to 0+
  let u : ℕ → ℝ := fun n => t / ((n : ℝ) + 2)
  have hu_pos : ∀ n, 0 < u n := fun n => div_pos ht (by positivity)
  have hu_lt : ∀ n, u n < t := fun n => by
    dsimp [u]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    nlinarith
  have hu_anti : Antitone u := by
    intro m n hmn
    dsimp [u]
    gcongr
  have hu_tend : Tendsto u atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hu_pos⟩
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [u] using tendsto_const_nhds.div_atTop h1
  have hIoc_eq : Set.Ioc 0 t = ⋃ n : ℕ, Set.Ioc (u n) t := by
    ext s
    simp only [Set.mem_Ioc, Set.mem_iUnion]
    constructor
    · rintro ⟨hs0, hst⟩
      obtain ⟨N, hN⟩ := exists_nat_gt (t / s)
      refine ⟨N, ?_, hst⟩
      dsimp [u]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 2)]
      have h1 : t < (N : ℝ) * s := by rwa [div_lt_iff₀ hs0] at hN
      nlinarith
    · rintro ⟨n, h1, h2⟩
      exact ⟨(hu_pos n).trans h1, h2⟩
  -- Each piece is IntegrableOn
  have hint_n : ∀ n, IntegrableOn (leftDeriv ϕ) (Set.Ioc (u n) t) := by
    intro n
    have hsub : Set.uIcc (u n) t ⊆ {s | 0 < s ∧ ENNReal.ofReal s < η} := by
      rw [Set.uIcc_of_le (hu_lt n).le]
      intro s hs
      exact ⟨(hu_pos n).trans_le hs.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2) htη⟩
    have hi : IntervalIntegrable (leftDeriv ϕ) volume (u n) t :=
      (hanti.mono hsub).intervalIntegrable
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (hu_lt n).le).mp hi
  -- AEStronglyMeasurable on Set.Ioc 0 t via countable union
  have haesm : AEStronglyMeasurable (leftDeriv ϕ) (volume.restrict (Set.Ioc 0 t)) := by
    rw [hIoc_eq, aestronglyMeasurable_iUnion_iff]
    exact fun n => (hint_n n).aestronglyMeasurable
  -- Compute lintegral of ENNReal.ofReal (leftDeriv ϕ s) on Set.Ioc 0 t via monotone convergence
  have hnonneg_Ioc : ∀ s ∈ Set.Ioc 0 t, 0 ≤ leftDeriv ϕ s := fun s hs =>
    (hpos s hs.1 (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2) htη)).le
  have hlint_n : ∀ n, ∫⁻ s in Set.Ioc (u n) t, ENNReal.ofReal (leftDeriv ϕ s) =
      ENNReal.ofReal (ϕ t - ϕ (u n)) := by
    intro n
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (u n) t)] leftDeriv ϕ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hnonneg_Ioc s ⟨(hu_pos n).trans hs.1, hs.2⟩
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_n n) hnn]
    congr 1
    rw [← intervalIntegral.integral_of_le (hu_lt n).le]
    exact intervalIntegral_leftDeriv_eq_sub hη hconc hϕ (hu_pos n) (hu_lt n) htη
  have hlint_eq : ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (leftDeriv ϕ s) = ENNReal.ofReal (ϕ t) := by
    have hmon : Monotone (fun n => Set.Ioc (u n) t) := fun m n hmn =>
      Set.Ioc_subset_Ioc_left (hu_anti hmn)
    have h_tend_lint : Tendsto (fun n => ∫⁻ s in Set.Ioc (u n) t, ENNReal.ofReal (leftDeriv ϕ s))
        atTop (𝓝 (∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (leftDeriv ϕ s))) := by
      let μ := volume.restrict (Set.Ioc 0 t)
      let g : ℕ → ℝ → ℝ≥0∞ := fun n =>
        (Set.Ioc (u n) t).indicator (fun s => ENNReal.ofReal (leftDeriv ϕ s))
      have hg_meas : ∀ n, AEMeasurable (g n) μ := fun n =>
        (haesm.aemeasurable.ennreal_ofReal).indicator measurableSet_Ioc
      have hg_mono : ∀ᵐ s ∂μ, Monotone (fun n => g n s) := by
        filter_upwards with s m n hmn
        exact Set.indicator_le_indicator_of_subset (hmon hmn) (fun _ => bot_le) s
      have hg_sup : (fun s => ⨆ n, g n s) =ᵐ[μ] (fun s => ENNReal.ofReal (leftDeriv ϕ s)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [hIoc_eq, Set.mem_iUnion] at hs
        obtain ⟨n₀, hn₀⟩ := hs
        refine le_antisymm ?_ ?_
        · exact iSup_le fun n => Set.indicator_le_self _ _ s
        · refine le_iSup_of_le n₀ ?_
          simp [g, hn₀]
      have hlint_g : ∀ n, ∫⁻ s, g n s ∂μ = ∫⁻ s in Set.Ioc (u n) t, ENNReal.ofReal (leftDeriv ϕ s) := by
        intro n
        have hsub : Set.Ioc (u n) t ⊆ Set.Ioc 0 t := Set.Ioc_subset_Ioc_left (hu_pos n).le
        rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.mpr hsub]
      have hsup_eq : ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (leftDeriv ϕ s) =
          ⨆ n, ∫⁻ s in Set.Ioc (u n) t, ENNReal.ofReal (leftDeriv ϕ s) := by
        calc ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (leftDeriv ϕ s)
            = ∫⁻ s, (⨆ n, g n s) ∂μ := (lintegral_congr_ae hg_sup).symm
          _ = ⨆ n, ∫⁻ s, g n s ∂μ := lintegral_iSup' hg_meas hg_mono
          _ = ⨆ n, ∫⁻ s in Set.Ioc (u n) t, ENNReal.ofReal (leftDeriv ϕ s) := by
              simp_rw [hlint_g]
      rw [hsup_eq]
      exact tendsto_atTop_iSup fun m n hmn => lintegral_mono_set (hmon hmn)
    have h_tend_rhs : Tendsto (fun n => ENNReal.ofReal (ϕ t - ϕ (u n))) atTop
        (𝓝 (ENNReal.ofReal (ϕ t))) := by
      have hϕ_tend : Tendsto ϕ (𝓝[>] 0) (𝓝 0) := by
        have hcont : ContinuousWithinAt ϕ (Set.Ici 0) 0 := hϕ.2.2.1
        rw [ContinuousWithinAt, hϕ.2.1] at hcont
        exact hcont.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
      have h1 : Tendsto (fun n => ϕ t - ϕ (u n)) atTop (𝓝 (ϕ t)) := by
        simpa using (tendsto_const_nhds.sub (hϕ_tend.comp hu_tend))
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
    simp_rw [hlint_n] at h_tend_lint
    exact tendsto_nhds_unique h_tend_lint h_tend_rhs
  have hfin : HasFiniteIntegral (leftDeriv ϕ) (volume.restrict (Set.Ioc 0 t)) := by
    rw [HasFiniteIntegral]
    have h_ae : (fun s => ‖leftDeriv ϕ s‖ₑ) =ᵐ[volume.restrict (Set.Ioc 0 t)]
        (fun s => ENNReal.ofReal (leftDeriv ϕ s)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.enorm_eq_ofReal (hnonneg_Ioc s hs)]
    rw [lintegral_congr_ae h_ae, hlint_eq]
    exact ENNReal.ofReal_lt_top
  have hint : IntegrableOn (leftDeriv ϕ) (Set.Ioc 0 t) := ⟨haesm, hfin⟩
  have hint_eq : ∫ s in Set.Ioc 0 t, leftDeriv ϕ s = ϕ t := by
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 t)] leftDeriv ϕ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hnonneg_Ioc s hs
    have h1 := ofReal_integral_eq_lintegral_ofReal hint hnn
    rw [hlint_eq] at h1
    have hϕt_nn : 0 ≤ ϕ t := hϕ.1 t ⟨ht.le, htη⟩
    have hint_nn : 0 ≤ ∫ s in Set.Ioc 0 t, leftDeriv ϕ s :=
      integral_nonneg_of_ae hnn
    exact (ENNReal.ofReal_eq_ofReal_iff hint_nn hϕt_nn).mp h1
  exact ⟨hint, hint_eq, htend⟩
