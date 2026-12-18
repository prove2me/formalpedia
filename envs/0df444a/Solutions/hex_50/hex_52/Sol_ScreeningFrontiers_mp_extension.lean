-- Prove2me | solution 1 for ScreeningFrontiers.mp_extension
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:59:16.65714+00:00
-- url     : https://prove2.me/submissions/cb70ba2a-992a-4c10-afe4-ac5e0276b450

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Definitions.hex_30.hex_27.Def_ScreeningFrontiers_AdjLottery

open MeasureTheory Set ScreeningFrontiers

noncomputable def mpx_best (u : ℕ → ℝ → ℝ) : ℕ → ℝ → ℕ
  | 0, _ => 0
  | (k+1), t => if u (mpx_best u k t) t < u k t then k else mpx_best u k t

theorem mpx_best_succ (u : ℕ → ℝ → ℝ) (k : ℕ) (t : ℝ) :
    mpx_best u (k+1) t = if u (mpx_best u k t) t < u k t then k else mpx_best u k t := rfl

theorem mpx_best_lt (u : ℕ → ℝ → ℝ) (t : ℝ) : ∀ k : ℕ, mpx_best u (k+1) t ≤ k := by
  intro k
  induction k with
  | zero => rw [mpx_best_succ]; split_ifs <;> rfl
  | succ k ih =>
    rw [mpx_best_succ]
    split_ifs
    · exact le_rfl
    · omega

theorem mpx_best_max (u : ℕ → ℝ → ℝ) (t : ℝ) :
    ∀ k : ℕ, ∀ i < k, u i t ≤ u (mpx_best u k t) t := by
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    rw [mpx_best_succ]
    split_ifs with h
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · exact (ih i hi).trans h.le
      · rw [hi]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · exact ih i hi
      · rw [hi]; exact not_lt.1 h

theorem mpx_meas_comp {u : ℕ → ℝ → ℝ} (hu : ∀ j, Measurable (u j)) {b : ℝ → ℕ}
    (hb : Measurable b) : Measurable (fun t => u (b t) t) := by
  have h : Measurable (fun p : ℝ × ℕ => u p.2 p.1) :=
    measurable_from_prod_countable_left (fun j => hu j)
  exact h.comp (measurable_id.prodMk hb)

theorem mpx_best_meas {u : ℕ → ℝ → ℝ} (hu : ∀ j, Measurable (u j)) :
    ∀ k, Measurable (mpx_best u k) := by
  intro k
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have he : mpx_best u (k+1) = fun t => if u (mpx_best u k t) t < u k t then k
        else mpx_best u k t := by
      funext t; rfl
    rw [he]
    exact Measurable.ite (measurableSet_lt (mpx_meas_comp hu ih) (hu k)) measurable_const ih

theorem mpx_bound_fin {n : ℕ} {T : Set ℝ} (f : ℕ → ℝ → ℝ)
    (hf : ∀ j, ∃ C, j < n → ∀ t ∈ T, |f j t| ≤ C) :
    ∃ M, ∀ j < n, ∀ t ∈ T, |f j t| ≤ M := by
  choose C hC using hf
  refine ⟨∑ j ∈ Finset.range n, |C j|, fun j hj t ht => ?_⟩
  calc |f j t| ≤ C j := hC j hj t ht
    _ ≤ |C j| := le_abs_self _
    _ ≤ ∑ j ∈ Finset.range n, |C j| :=
        Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.2 hj)

theorem solution {α : Type*} [MeasurableSpace α]
    (T : Set ℝ) (hT : IsCompact T) (μ : Measure ℝ) (hμ : IsTypeDistribution T μ)
    (lam : ℝ → ℝ) (hlam : ContinuousOn lam T) (hlam0 : ∀ t ∈ T, 0 ≤ lam t)
    (v : α → ℝ → ℝ) (n : ℕ) (hn : 0 < n) (r : ℕ → ℝ) (y : ℕ → α) (q lw : ℕ → ℝ)
    (hr : ∀ i < n, r i ∈ T) (hcont : ∀ i < n, ContinuousOn (v (y i)) T)
    (hIC : ∀ i < n, ∀ j < n, v (y j) (r i) - q j ≤ v (y i) (r i) - q i)
    (hIR : ∀ i < n, 0 ≤ v (y i) (r i) - q i)
    (K : ℝ) (hq : ∀ i < n, |q i| ≤ K) (hU : ∀ i < n, v (y i) (r i) - q i ≤ K)
    (cell : ℝ → ℕ) (hcell : Measurable cell) (hcellT : ∀ t ∈ T, cell t < n)
    (ω ωl η : ℝ) (hωl0 : 0 ≤ ωl) (hη : 0 < η) (hη1 : η ≤ 1)
    (hω : ∀ t ∈ T, ∀ j < n, |v (y j) t - v (y j) (r (cell t))| ≤ ω)
    (hωl : ∀ t ∈ T, lw (cell t) ≤ lam t + ωl) :
    ∃ m : Mech α, Regular v μ m ∧ RangeIn T (y '' Iio n) m ∧ IC v T m ∧ IR v T m ∧
      ∑ i ∈ Finset.range n, (μ {t | cell t = i}).toReal * (lw i * (v (y i) (r i) - q i) + q i)
        - (ωl * K + 2 * η * K + ω + 2 * ω / η) ≤ objective v μ lam m := by
  classical
  have : IsProbabilityMeasure μ := hμ.1
  have hTm : MeasurableSet T := hT.isClosed.measurableSet
  have hae : ∀ᵐ t ∂μ, t ∈ T := by
    rw [ae_iff]; exact hμ.2
  -- measurable stand-ins
  obtain ⟨w, hwT, hwm⟩ : ∃ w : ℕ → ℝ → ℝ,
      (∀ j < n, ∀ t ∈ T, w j t = v (y j) t) ∧ ∀ j, Measurable (w j) := by
    refine ⟨fun j => if j < n then T.piecewise (v (y j)) (fun _ => 0) else fun _ => 0,
      fun j hj t ht => ?_, fun j => ?_⟩
    · simp [hj, Set.piecewise_eq_of_mem _ _ _ ht]
    · by_cases hj : j < n
      · simp only [hj, if_true]
        exact ContinuousOn.measurable_piecewise (hcont j hj) continuousOn_const hTm
      · simp only [hj, if_false]; exact measurable_const
  obtain ⟨lamT, hlT, hlm⟩ : ∃ lamT : ℝ → ℝ, (∀ t ∈ T, lamT t = lam t) ∧ Measurable lamT :=
    ⟨T.piecewise lam (fun _ => 0), fun t ht => Set.piecewise_eq_of_mem _ _ _ ht,
      ContinuousOn.measurable_piecewise hlam continuousOn_const hTm⟩
  obtain ⟨Mv, hMv⟩ : ∃ M, ∀ j < n, ∀ t ∈ T, |v (y j) t| ≤ M := by
    apply mpx_bound_fin (fun j t => v (y j) t)
    intro j
    by_cases hj : j < n
    · obtain ⟨C, hC⟩ := hT.exists_bound_of_continuousOn (hcont j hj)
      exact ⟨C, fun _ t ht => by simpa [Real.norm_eq_abs] using hC t ht⟩
    · exact ⟨0, fun h => absurd h hj⟩
  obtain ⟨L, hL⟩ := hT.exists_bound_of_continuousOn hlam
  have hω0 : 0 ≤ ω := by
    obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    by_cases hTe : T.Nonempty
    · obtain ⟨t, ht⟩ := hTe
      exact (abs_nonneg _).trans (hω t ht 0 hn)
    · exfalso
      have : T = ∅ := Set.not_nonempty_iff_eq_empty.1 hTe
      exact hTe ⟨r 0, hr 0 hn⟩
  -- prices and utilities
  set c : ℝ := ω + η * K with hc
  set q' : ℕ → ℝ := fun j => (1 - η) * q j - c with hq'
  set u : ℕ → ℝ → ℝ := fun j t => w j t - q' j with hu
  have hum : ∀ j, Measurable (u j) := fun j => (hwm j).sub measurable_const
  set B : ℝ → ℕ := mpx_best u n with hBdef
  have hBm : Measurable B := mpx_best_meas hum n
  have hB : ∀ t, B t < n := by
    intro t
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have := mpx_best_lt u t k
    show mpx_best u (k+1) t < k + 1
    omega
  have hBmax : ∀ t, ∀ i < n, u i t ≤ u (B t) t := fun t => mpx_best_max u t n
  let m : Mech α := ⟨fun t => y (B t), fun t => q' (B t)⟩
  -- bound on q'
  set Q : ℝ := ∑ j ∈ Finset.range n, |q' j| with hQ
  have hQb : ∀ t, |q' (B t)| ≤ Q := fun t =>
    Finset.single_le_sum (f := fun j => |q' j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (hB t))
  have hpaym : Measurable (fun t => q' (B t)) := (measurable_from_nat (f := q')).comp hBm
  have hwBm : Measurable (fun t => w (B t) t) := mpx_meas_comp hwm hBm
  have hvae : (fun t => w (B t) t) =ᵐ[μ] (fun t => v (y (B t)) t) := by
    filter_upwards [hae] with t ht
    exact hwT _ (hB t) t ht
  have hwBint : Integrable (fun t => w (B t) t) μ := by
    refine Integrable.of_bound hwBm.aestronglyMeasurable Mv ?_
    filter_upwards [hae] with t ht
    rw [Real.norm_eq_abs, hwT _ (hB t) t ht]
    exact hMv _ (hB t) t ht
  have hpayint : Integrable (fun t => q' (B t)) μ := by
    refine Integrable.of_bound hpaym.aestronglyMeasurable Q ?_
    exact Filter.Eventually.of_forall (fun t => by rw [Real.norm_eq_abs]; exact hQb t)
  -- key pointwise facts
  have hUk : ∀ t ∈ T, v (y (cell t)) (r (cell t)) - q (cell t) ≤ v (y (B t)) t - q' (B t) := by
    intro t ht
    have hk := hcellT t ht
    have h1 := hBmax t (cell t) hk
    simp only [hu] at h1
    rw [hwT _ hk t ht, hwT _ (hB t) t ht] at h1
    have h2 := (abs_le.1 (hω t ht (cell t) hk)).1
    have h3 := (abs_le.1 (hq (cell t) hk)).1
    have h4 : 0 ≤ η * (q (cell t) + K) := mul_nonneg hη.le (by linarith)
    simp only [hq', hc] at h1 ⊢
    nlinarith
  have hpay : ∀ t ∈ T, q (cell t) - (2 * η * K + ω + 2 * ω / η) ≤ q' (B t) := by
    intro t ht
    have hk := hcellT t ht
    have hj := hB t
    have h1 := hBmax t (cell t) hk
    simp only [hu] at h1
    rw [hwT _ hk t ht, hwT _ hj t ht] at h1
    have h2 := (abs_le.1 (hω t ht (cell t) hk)).1
    have h2' := (abs_le.1 (hω t ht (B t) hj)).2
    have h5 := hIC (cell t) hk (B t) hj
    have h6 := (abs_le.1 (hq (B t) hj)).2
    have hd : -(2 * ω) ≤ (q (B t) - q (cell t)) * η := by
      simp only [hq', hc] at h1
      nlinarith
    have hd' : -(2 * ω) / η ≤ q (B t) - q (cell t) := (div_le_iff₀ hη).2 hd
    have h7 : η * q (B t) ≤ η * K := mul_le_mul_of_nonneg_left h6 hη.le
    have h8 : -(2 * ω) / η = -(2 * ω / η) := by ring
    rw [h8] at hd'
    simp only [hq', hc]
    nlinarith
  have hpt : ∀ t ∈ T, lw (cell t) * (v (y (cell t)) (r (cell t)) - q (cell t)) + q (cell t)
      - (ωl * K + 2 * η * K + ω + 2 * ω / η)
      ≤ lam t * (v (y (B t)) t - q' (B t)) + q' (B t) := by
    intro t ht
    have hk := hcellT t ht
    have a1 := hUk t ht
    have a2 := hpay t ht
    have a3 := hIR (cell t) hk
    have a4 := hU (cell t) hk
    have a5 := hωl t ht
    have a6 := hlam0 t ht
    have b1 : lam t * (v (y (cell t)) (r (cell t)) - q (cell t)) ≤
        lam t * (v (y (B t)) t - q' (B t)) := mul_le_mul_of_nonneg_left a1 a6
    have b2 : (lw (cell t) - ωl) * (v (y (cell t)) (r (cell t)) - q (cell t)) ≤
        lam t * (v (y (cell t)) (r (cell t)) - q (cell t)) :=
      mul_le_mul_of_nonneg_right (by linarith) a3
    have b3 : ωl * (v (y (cell t)) (r (cell t)) - q (cell t)) ≤ ωl * K :=
      mul_le_mul_of_nonneg_left a4 hωl0
    nlinarith
  refine ⟨m, ⟨measurable_from_nat.comp hBm, hpaym, hwBint.congr hvae, hpayint⟩,
    fun t _ => ⟨B t, hB t, rfl⟩, ?_, ?_, ?_⟩
  · intro t ht s _
    have h1 := hBmax t (B s) (hB s)
    simp only [hu] at h1
    rw [hwT _ (hB s) t ht, hwT _ (hB t) t ht] at h1
    exact h1
  · intro t ht
    have := hUk t ht
    have := hIR (cell t) (hcellT t ht)
    show 0 ≤ v (y (B t)) t - q' (B t)
    linarith
  · -- integration
    set E : ℝ := ωl * K + 2 * η * K + ω + 2 * ω / η with hE
    set F : ℕ → ℝ := fun i => lw i * (v (y i) (r i) - q i) + q i with hF
    let G : ℝ → ℝ := fun t => lamT t * (w (B t) t - q' (B t)) + q' (B t)
    let H : ℝ → ℝ := fun t =>
      ∑ i ∈ Finset.range n, ({t | cell t = i} : Set ℝ).indicator (fun _ => F i) t - E
    have hcm : ∀ i, MeasurableSet ({t | cell t = i} : Set ℝ) := fun i =>
      measurableSet_eq_fun hcell measurable_const
    have hobj : objective v μ lam m = ∫ t, G t ∂μ := by
      unfold objective
      apply integral_congr_ae
      filter_upwards [hae] with t ht
      simp only [G, m, hlT t ht, hwT _ (hB t) t ht]
    have hGint : Integrable G μ := by
      refine Integrable.add ?_ hpayint
      refine Integrable.of_bound ((hlm.mul (hwBm.sub hpaym)).aestronglyMeasurable)
        (L * (Mv + Q)) ?_
      filter_upwards [hae] with t ht
      rw [Real.norm_eq_abs, abs_mul]
      have e1 : |lamT t| ≤ L := by rw [hlT t ht]; simpa [Real.norm_eq_abs] using hL t ht
      have e2 : |w (B t) t - q' (B t)| ≤ Mv + Q := by
        rw [hwT _ (hB t) t ht]
        exact (abs_sub _ _).trans (add_le_add (hMv _ (hB t) t ht) (hQb t))
      exact mul_le_mul e1 e2 (abs_nonneg _) ((abs_nonneg _).trans e1)
    have hind : ∀ i, Integrable (({t | cell t = i} : Set ℝ).indicator (fun _ => F i)) μ :=
      fun i => (integrable_const (F i)).indicator (hcm i)
    have hHint : Integrable H μ :=
      (integrable_finsetSum _ (fun i _ => hind i)).sub (integrable_const E)
    have hHG : H ≤ᵐ[μ] G := by
      filter_upwards [hae] with t ht
      have hk := hcellT t ht
      have hs : ∑ i ∈ Finset.range n, ({t | cell t = i} : Set ℝ).indicator (fun _ => F i) t
          = F (cell t) := by
        rw [Finset.sum_eq_single (cell t)]
        · simp
        · intro i _ hi
          rw [Set.indicator_of_notMem]
          simp only [Set.mem_setOf_eq]
          exact fun h => hi h.symm
        · intro h; exact absurd (Finset.mem_range.2 hk) h
      simp only [H, G, hlT t ht, hwT _ (hB t) t ht]
      rw [hs]
      exact hpt t ht
    have hHval : ∫ t, H t ∂μ = ∑ i ∈ Finset.range n, (μ {t | cell t = i}).toReal * F i - E := by
      simp only [H]
      rw [integral_sub (integrable_finsetSum _ (fun i _ => hind i)) (integrable_const E),
        integral_finsetSum _ (fun i _ => hind i)]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        rw [integral_indicator_const _ (hcm i), smul_eq_mul, measureReal_def]
      · simp
    rw [hobj]
    have := integral_mono_ae hHint hGint hHG
    rw [hHval] at this
    exact this
