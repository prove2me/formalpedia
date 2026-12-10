-- Prove2me | solution 1 for AdaptiveRefresh.Main.decremental_additive_continuous
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-10T00:49:14.501001+00:00
-- url     : https://prove2.me/submissions/d1697f95-5b55-4122-a8da-6f6ae9214b85
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_a6.hex_90.Thm_AdaptiveRefresh_Main_amplified_refresh_event
import Theorems.hex_4e.hex_a6.Thm_AdaptiveRefresh_Main_refresh_RAM_event_transfer

open MeasureTheory AdaptiveRefresh.Main

theorem solution (h : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ (K : ℕ) (P : OnlineProgram) (B : ResourceBounds),
      1 ≤ K ∧ PositiveBounds B ∧ B.sizeConstant = (10 ^ 4 : ℝ) * K ∧
      B.sizeLogExponent = 2 ∧ B.sizeAccuracyExponent = 2 ∧
      ∀ (n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy),
        0 < η → η < 1 / 2 → ValidGraph n G → G.length ≤ m →
        (∀ e ∈ G, e.weight = 1) → T ≤ (n + m + 2) ^ h → Measurable S →
        successLowerBound m c ≤ continuousTapeLaw
          (Successful P B n m 0 T η G true S
            (fun G' H => opNorm (laplacian n H - laplacian n G') ≤
              η * initialMaxDegree n G)) := by
  obtain ⟨K, hK, analysis⟩ := amplified_refresh_event h c hc
  obtain ⟨L, P, B, hL, hB, hsize, hlog, hacc, transfer⟩ :=
    refresh_RAM_event_transfer h c hc K hK
  refine ⟨L, P, B, hL, hB, hsize, hlog, hacc, ?_⟩
  intro n m T η G S hη hη' hG hm hw hT hS
  obtain ⟨S', hs', compare⟩ := transfer n m T η G S hη hη' hG hm hw hT hS
  let Q := fun live H => opNorm (laplacian n H - laplacian n live) ≤ η * initialMaxDegree n G
  have permLap {G H : Graph} (hp : G.Perm H) : laplacian n G = laplacian n H := by
    have hadj : adjacency n G = adjacency n H := by
      ext i j
      exact (hp.map _).sum_eq
    have hd : degree n G = degree n H := by
      funext v
      change (∑ u, adjacency n G v u) = ∑ u, adjacency n H v u
      rw [hadj]
    change Matrix.diagonal (degree n G) - adjacency n G = Matrix.diagonal (degree n H) - adjacency n H
    rw [hd, hadj]
  have hΔ : 0 ≤ initialMaxDegree n G := by
    have fold (l : List ℝ) (x : ℝ) : x ≤ l.foldl max x := by
      induction l generalizing x with
      | nil => rfl
      | cons y ys ih => exact (le_max_left x y).trans (ih _)
    exact fold _ 0
  have hbad := compare Q (by
    intro live H hp
    dsimp [Q]
    rw [permLap hp, sub_self]
    simpa [opNorm] using mul_nonneg hη.le hΔ) (by
    intro live live' H H' hl hh hhQ
    simpa only [Q, ← permLap hl, ← permLap hh] using hhQ)
  have ha := analysis n m T η G S' hη hη' hG hm hw hT hs'
  let good : Set (ℕ → ℝ) := Successful P B n m 0 T η G true S Q
  have hd : 0 ≤ budgetFailureHalf m c := div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num)
  have hsum : continuousTapeLaw goodᶜ ≤ ENNReal.ofReal (Real.rpow (max 2 m : ℕ) (-c)) := by
    apply hbad.trans
    calc
      _ ≤ ENNReal.ofReal (budgetFailureHalf m c) + ENNReal.ofReal (budgetFailureHalf m c) :=
        add_le_add ha le_rfl
      _ = ENNReal.ofReal (Real.rpow (max 2 m : ℕ) (-c)) := by rw [← ENNReal.ofReal_add hd hd]; apply congrArg ENNReal.ofReal; unfold budgetFailureHalf; ring
  have hδ : 0 ≤ Real.rpow (max 2 m : ℕ) (-c) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  change ENNReal.ofReal (1 - Real.rpow (max 2 m : ℕ) (-c)) ≤ continuousTapeLaw good
  rw [ENNReal.ofReal_sub _ hδ, ENNReal.ofReal_one]
  apply tsub_le_iff_right.mpr
  have hu := measure_union_le (μ := continuousTapeLaw) good goodᶜ
  rw [Set.union_compl_self, measure_univ] at hu
  exact hu.trans (add_le_add le_rfl hsum)
