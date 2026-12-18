-- Prove2me | solution 1 for DiffusionBanner.myerson_lemma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:27:52.504795+00:00
-- url     : https://prove2.me/submissions/6a01cc78-ec8b-473c-89d7-b307c3fd4239

import Definitions.hex_ef.hex_b2.Def_DiffusionBanner_Mechanism

open DiffusionBanner Function MeasureTheory Set

private theorem truthful {n : ℕ} (x : (Fin n → ℝ) → Fin n → ℝ) (i : Fin n) (b : Fin n → ℝ)
    (mono : MonotoneOn (fun z => x (update b i z) i) (Ici 0)) :
    IsTruthfulAt x (myersonPayment x) i b := by
  let f := fun z => x (update b i z) i
  change MonotoneOn f _ at mono
  have intg {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) : IntervalIntegrable f volume a c :=
    (mono.mono (by rw [uIcc_of_le hac]; exact fun z hz => ha.trans hz.1)).intervalIntegrable
  intro m hm r hr
  simp only [utility, myersonPayment, update_self, update_idem]
  change m * f r - (r * f r - ∫ z in 0..r, f z) ≤ m * f m - (m * f m - ∫ z in 0..m, f z)
  rcases le_total r m with h | h
  · have h₁ := intervalIntegral.integral_mono_on h (intervalIntegrable_const (c := f r))
        (intg hr h) (fun z hz => mono hr (hr.trans hz.1) hz.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h₁
    linarith [intervalIntegral.integral_add_adjacent_intervals (intg le_rfl hr) (intg hr h)]
  · have h₁ := intervalIntegral.integral_mono_on h (intg hm h) (intervalIntegrable_const (c := f r))
        (fun z hz => mono (hm.trans hz.1) hr hz.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h₁
    linarith [intervalIntegral.integral_add_adjacent_intervals (intg le_rfl hm) (intg hm h)]

-- On a uniform grid, the endpoint allocation bounds both truthful utility increments.
private theorem constant_gap (f u v : ℝ → ℝ)
    (hu : ∀ a c, 0 ≤ a → 0 ≤ c → (c-a)*f a ≤ u c-u a)
    (hv : ∀ a c, 0 ≤ a → 0 ≤ c → (c-a)*f a ≤ v c-v a)
    (z : ℝ) (hz : 0 ≤ z) : u z - v z = u 0 - v 0 := by
  have bound (U V : ℝ → ℝ)
      (hU : ∀ a c, 0 ≤ a → 0 ≤ c → (c-a)*f a ≤ U c-U a)
      (hV : ∀ a c, 0 ≤ a → 0 ≤ c → (c-a)*f a ≤ V c-V a) :
      U z - V z ≤ U 0 - V 0 := by
    by_contra! bad
    obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (z*(f z-f 0)/(U z-V z-(U 0-V 0))))
    have pos : 0 < (N : ℝ) := lt_of_le_of_lt (le_max_left ..) hN
    let d := z / N
    have hd : 0 ≤ d := div_nonneg hz pos.le
    have grid (k : ℕ) :
        U (k*d) - V (k*d) - (U 0-V 0) ≤ d * (f (k*d) - f 0) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, add_mul, one_mul]
        have ha : 0 ≤ (k:ℝ)*d := mul_nonneg (by positivity) hd
        have hc := add_nonneg ha hd
        linarith [hU (k*d+d) (k*d) hc ha, hV (k*d) (k*d+d) ha hc]
    have hNd : (N:ℝ)*d = z := by dsimp [d]; field_simp
    have last := grid N
    rw [hNd] at last
    have small := (div_lt_iff₀ (sub_pos.mpr bad)).mp ((le_max_right ..).trans_lt hN)
    have big := mul_le_mul_of_nonneg_left last pos.le
    rw [← mul_assoc, hNd] at big
    linarith
  exact le_antisymm (bound u v hu hv) (by linarith [bound v u hv hu])

theorem solution {n : ℕ} (x : (Fin n → ℝ) → Fin n → ℝ) (i : Fin n) (b : Fin n → ℝ)
    (hmono : MonotoneOn (fun z => x (update b i z) i) (Set.Ici 0)) :
    IsTruthfulAt x (myersonPayment x) i b ∧
      ∀ p' : (Fin n → ℝ) → Fin n → ℝ, IsTruthfulAt x p' i b →
        ∃ C : ℝ, ∀ z : ℝ, 0 ≤ z →
          p' (update b i z) i = myersonPayment x (update b i z) i + C := by
  have ht := truthful x i b hmono
  refine ⟨ht, ?_⟩
  intro p hp
  let U := fun (q : (Fin n → ℝ) → Fin n → ℝ) (a : ℝ) => utility x q i a (update b i a)
  have inc q (hq : IsTruthfulAt x q i b) (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
      (c-a)*x (update b i a) i ≤ U q c - U q a := by
    have H := hq c hc a ha
    dsimp [U, utility] at *
    linarith
  refine ⟨U (myersonPayment x) 0 - U p 0, fun z hz => ?_⟩
  have H := constant_gap _ _ _ (inc _ ht) (inc _ hp) z hz
  dsimp only [U, utility] at *
  linarith
