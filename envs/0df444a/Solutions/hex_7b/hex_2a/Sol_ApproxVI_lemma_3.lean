-- Prove2me | solution 1 for ApproxVI.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T18:19:22.572164+00:00
-- url     : https://prove2.me/submissions/48fb0ce4-7587-4d47-8c74-8bdb2f8f7806

import Mathlib
import Definitions.hex_a1.hex_f9.Def_ApproxVI_Xl
import Definitions.hex_41.hex_25.Def_ApproxVI_Yc
import Definitions.hex_06.hex_bd.Def_ApproxVI_Gc
import Definitions.hex_07.hex_29.Def_ApproxVI_Wl

open ApproxVI Filter MeasureTheory

theorem lemma3_tSeq_succ (a : ℕ → ℝ) (k : ℕ) : tSeq a (k + 1) = tSeq a k + a k := by
  simp [tSeq, Finset.sum_range_succ]

theorem lemma3_tSeq_nonneg (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (k : ℕ) : 0 ≤ tSeq a k :=
  Finset.sum_nonneg fun m _ => (ha m).le

theorem lemma3_seg (a : ℕ → ℝ)
    (ha_div : Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop atTop) (s : ℝ) (hs : 0 ≤ s) :
    tSeq a (segIdx a s) ≤ s ∧ s < tSeq a (segIdx a s + 1) := by
  have hne : {n : ℕ | s < tSeq a (n + 1)}.Nonempty := by
    obtain ⟨N, hN⟩ := (ha_div.eventually_gt_atTop s).exists_forall_of_atTop
    exact ⟨N, hN (N + 1) (by omega)⟩
  refine ⟨?_, Nat.sInf_mem hne⟩
  unfold segIdx
  rcases h : sInf {n : ℕ | s < tSeq a (n + 1)} with _ | j
  · simpa [tSeq] using hs
  · have hj : j < sInf {n : ℕ | s < tSeq a (n + 1)} := by omega
    exact not_lt.mp (Nat.notMem_of_lt_sInf hj)

theorem lemma3_seg_eq (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (ha_div : Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop atTop) (k : ℕ) (s : ℝ)
    (h1 : tSeq a k ≤ s) (h2 : s < tSeq a (k + 1)) : segIdx a s = k := by
  have hs : 0 ≤ s := (lemma3_tSeq_nonneg a ha k).trans h1
  have mono : Monotone (tSeq a) := monotone_nat_of_le_succ fun n => by
    rw [lemma3_tSeq_succ]; linarith [ha n]
  obtain ⟨g1, g2⟩ := lemma3_seg a ha_div s hs
  rcases lt_trichotomy (segIdx a s) k with h | h | h
  · have := mono (show segIdx a s + 1 ≤ k by omega); linarith
  · exact h
  · have := mono (show k + 1 ≤ segIdx a s by omega); linarith

/-- On `[t_k, s]` with `s ≤ t_{k+1}`, `Yc` is `y_k` except at the right end. -/
theorem lemma3_piece {d : ℕ} (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (ha_div : Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop atTop) (y : ℕ → Fin d → ℝ)
    (k : ℕ) (s : ℝ) (h1 : tSeq a k ≤ s) (h2 : s ≤ tSeq a (k + 1)) :
    IntervalIntegrable (Yc a y) volume (tSeq a k) s ∧
      ∫ τ in tSeq a k..s, Yc a y τ = (s - tSeq a k) • y k := by
  have heq : Set.EqOn (Yc a y) (fun _ => y k) (Set.Ioo (tSeq a k) s) := by
    intro τ hτ
    simp only [Yc]
    rw [lemma3_seg_eq a ha ha_div k τ hτ.1.le (lt_of_lt_of_le hτ.2 h2)]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h1]
    exact (integrableOn_const (by simp)).congr_fun heq.symm measurableSet_Ioo
  · rw [intervalIntegral.integral_of_le h1, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo heq]
    simp [h1]

theorem lemma3_int {d : ℕ} (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (ha_div : Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop atTop) (y : ℕ → Fin d → ℝ)
    (k : ℕ) : ∀ s, tSeq a k ≤ s → s ≤ tSeq a (k + 1) →
      IntervalIntegrable (Yc a y) volume 0 s ∧
        ∫ τ in (0 : ℝ)..s, Yc a y τ =
          (∑ m ∈ Finset.range k, a m • y m) + (s - tSeq a k) • y k := by
  induction k with
  | zero =>
    intro s h1 h2
    have := lemma3_piece a ha ha_div y 0 s h1 h2
    simpa [tSeq] using this
  | succ k ih =>
    intro s h1 h2
    have hk := lemma3_tSeq_succ a k
    obtain ⟨i1, e1⟩ := ih (tSeq a (k + 1)) (by linarith [ha k]) le_rfl
    obtain ⟨i2, e2⟩ := lemma3_piece a ha ha_div y (k + 1) s h1 h2
    refine ⟨i1.trans i2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, e1, e2,
      Finset.sum_range_succ, hk]
    simp

theorem lemma3_main {d : ℕ} (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (ha_div : Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop atTop)
    (x xt y M g : ℕ → Fin d → ℝ)
    (hxt : ∀ n, xt (n + 1) = x n + a n • (y n + M (n + 1)))
    (hg : ∀ n, g n = x (n + 1) - (x n + a n • (y n + M (n + 1)))) (s : ℝ) (hs : 0 ≤ s) :
    IntervalIntegrable (Yc a y) volume 0 s ∧
      Xl a x xt s = x 0 + (∫ τ in (0 : ℝ)..s, Yc a y τ) + Wl a M s + Gc a g s := by
  obtain ⟨h1, h2⟩ := lemma3_seg a ha_div s hs
  set k := segIdx a s with hkdef
  obtain ⟨hi, hI⟩ := lemma3_int a ha ha_div y k s h1 h2.le
  refine ⟨hi, ?_⟩
  have hx : ∀ j, x j = x 0 + ∑ m ∈ Finset.range j, a m • y m +
      ∑ m ∈ Finset.range j, a m • M (m + 1) + ∑ m ∈ Finset.range j, g m := by
    intro j
    induction j with
    | zero => simp
    | succ j ihj =>
      simp only [Finset.sum_range_succ, hg j]
      rw [ihj]; simp only [smul_add]; abel
  have hak : a k ≠ 0 := (ha k).ne'
  have hlam : ((s - tSeq a k) / a k) • (a k • (y k + M (k + 1))) =
      (s - tSeq a k) • (y k + M (k + 1)) := by
    rw [smul_smul, div_mul_cancel₀ _ hak]
  have hlam2 : ((s - tSeq a k) / a k) • (a k • M (k + 1)) = (s - tSeq a k) • M (k + 1) := by
    rw [smul_smul, div_mul_cancel₀ _ hak]
  simp only [Xl, Wl, Gc, ← hkdef, hI, hxt, Finset.sum_range_succ]
  set c := (s - tSeq a k) / a k
  have e1 : (1 - c) • x k + c • (x k + a k • (y k + M (k + 1))) =
      x k + c • (a k • (y k + M (k + 1))) := by
    rw [sub_smul, one_smul, smul_add]; abel
  have e2 : ∀ W : Fin d → ℝ, (1 - c) • W + c • (W + a k • M (k + 1)) =
      W + c • (a k • M (k + 1)) := by
    intro W; rw [sub_smul, one_smul, smul_add]; abel
  rw [e1, e2, hlam, hlam2, hx k, smul_add]
  abel

theorem solution {d : ℕ} (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (ha_div : Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop atTop)
    (x xt y M g : ℕ → Fin d → ℝ)
    (hxt : ∀ n, xt (n + 1) = x n + a n • (y n + M (n + 1)))
    (hg : ∀ n, g n = x (n + 1) - (x n + a n • (y n + M (n + 1))))
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    Xl a x xt (tSeq a n + t) =
      Xl a x xt (tSeq a n + 0) + (∫ τ in (0 : ℝ)..t, Yc a y (tSeq a n + τ)) +
        (Wl a M (tSeq a n + t) - Wl a M (tSeq a n)) +
        (Gc a g (tSeq a n + t) - Gc a g (tSeq a n)) := by
  have h0 := lemma3_tSeq_nonneg a ha n
  obtain ⟨i1, e1⟩ := lemma3_main a ha ha_div x xt y M g hxt hg (tSeq a n + t) (by linarith)
  obtain ⟨i0, e0⟩ := lemma3_main a ha ha_div x xt y M g hxt hg (tSeq a n) h0
  rw [intervalIntegral.integral_comp_add_left (fun τ => Yc a y τ), add_zero, e1, e0,
    ← intervalIntegral.integral_interval_sub_left i1 i0]
  abel
