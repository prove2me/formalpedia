-- Prove2me | solution 1 for ApproxVI.claim_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T18:18:58.06516+00:00
-- url     : https://prove2.me/submissions/84fb6ffd-8fbc-48db-9e5e-b7041b0e1a26

import Mathlib
import Definitions.hex_91.hex_f6.Def_ApproxVI_Ttilde
import Definitions.hex_b2.hex_0d.Def_ApproxVI_hausNu

open ApproxVI

open scoped ENNReal

theorem claim1_coord {d : ℕ} (ν : Fin d → ℝ) (hν : ∀ i, 0 < ν i) (x : Fin d → ℝ) (i : Fin d) :
    |x i| ≤ wNorm ν x * ν i := by
  have h : |x i| / ν i ≤ wNorm ν x :=
    le_ciSup (f := fun j => |x j| / ν j) (Set.finite_range _).bddAbove i
  rwa [div_le_iff₀ (hν i)] at h

theorem claim1_le {d : ℕ} (ν : Fin d → ℝ) (hν : ∀ i, 0 < ν i) (x : Fin d → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (h : ∀ i, |x i| ≤ C * ν i) : wNorm ν x ≤ C :=
  Real.iSup_le (fun i => by rw [div_le_iff₀ (hν i)]; exact h i) hC

theorem claim1_nonneg {d : ℕ} (ν : Fin d → ℝ) (hν : ∀ i, 0 < ν i) (x : Fin d → ℝ) :
    0 ≤ wNorm ν x :=
  Real.iSup_nonneg fun i => div_nonneg (abs_nonneg _) (hν i).le

theorem claim1_comm {d : ℕ} (ν a b : Fin d → ℝ) : wNorm ν (a - b) = wNorm ν (b - a) := by
  unfold wNorm; congr 1; ext i; simp only [Pi.sub_apply]; rw [abs_sub_comm]

theorem claim1_haus {d : ℕ} (ν : Fin d → ℝ) (hν : ∀ i, 0 < ν i)
    (T : (Fin d → ℝ) → (Fin d → ℝ)) (ε : ℝ) (hε : 0 < ε) (x y : Fin d → ℝ) :
    hausNu ν (Ttilde ν T ε x) (Ttilde ν T ε y) = ENNReal.ofReal (wNorm ν (T x - T y)) := by
  apply le_antisymm
  · apply sup_le
    · refine iSup₂_le fun p hp => (iInf₂_le (p - T x + T y) ?_).trans (le_of_eq ?_)
      · show p - T x + T y - T y ∈ ballNu ν ε
        rw [add_sub_cancel_right]; exact hp
      · congr 2; abel
    · refine iSup₂_le fun q hq => (iInf₂_le (q - T y + T x) ?_).trans (le_of_eq ?_)
      · show q - T y + T x - T x ∈ ballNu ν ε
        rw [add_sub_cancel_right]; exact hq
      · rw [claim1_comm]; congr 2; abel
  · set p : Fin d → ℝ := fun j =>
      T x j + (if 0 ≤ (T x - T y) j then ε * ν j else -(ε * ν j)) with hp
    have hpA : p ∈ Ttilde ν T ε x := by
      show wNorm ν (p - T x) ≤ ε
      refine claim1_le ν hν _ ε hε.le fun j => ?_
      have := hν j
      simp only [hp, Pi.sub_apply, add_sub_cancel_left]
      split_ifs <;> simp [abs_mul, abs_of_pos hε, abs_of_pos this]
    refine le_trans ?_ (le_sup_left.trans' (le_iSup₂ (f := fun x _ => distNu ν x _) p hpA))
    refine le_iInf₂ fun q hq => ENNReal.ofReal_le_ofReal ?_
    have hq' : wNorm ν (q - T y) ≤ ε := hq
    refine claim1_le ν hν _ _ (claim1_nonneg ν hν _) fun j => ?_
    have c1 := claim1_coord ν hν (q - T y) j
    have c2 := claim1_coord ν hν (p - q) j
    have hνj := hν j
    have hb : |(q - T y) j| ≤ ε * ν j :=
      c1.trans (mul_le_mul_of_nonneg_right hq' hνj.le)
    refine le_trans ?_ c2
    obtain ⟨hb1, hb2⟩ := abs_le.mp hb
    simp only [Pi.sub_apply] at hb1 hb2 ⊢
    simp only [hp]
    split_ifs with h
    · simp only [Pi.sub_apply] at h
      rw [abs_of_nonneg h]
      exact le_abs.mpr (Or.inl (by linarith))
    · simp only [Pi.sub_apply] at h
      rw [abs_of_neg (not_le.mp h)]
      exact le_abs.mpr (Or.inr (by linarith))

theorem solution {d : ℕ} (ν : Fin d → ℝ) (hν : ∀ i, 0 < ν i)
    (T : (Fin d → ℝ) → (Fin d → ℝ)) (ε : ℝ) (hε : 0 < ε) (x y : Fin d → ℝ) :
    (∃ xs ∈ Ttilde ν T ε x, ∃ ys ∈ Ttilde ν T ε y,
        ENNReal.ofReal (wNorm ν (xs - ys)) = hausNu ν (Ttilde ν T ε x) (Ttilde ν T ε y)) ∧
      ∀ x₀ ∈ Ttilde ν T ε x, ∀ y₀ ∈ Ttilde ν T ε y,
        ENNReal.ofReal (wNorm ν (x₀ - y₀)) ≤
          ENNReal.ofReal (2 * ε) + hausNu ν (Ttilde ν T ε x) (Ttilde ν T ε y) := by
  have h0 : ∀ z, T z ∈ Ttilde ν T ε z := fun z => by
    show wNorm ν (T z - T z) ≤ ε
    rw [sub_self]; exact claim1_le ν hν _ ε hε.le fun j => by simp [hε.le, (hν j).le, mul_nonneg]
  rw [claim1_haus ν hν T ε hε x y]
  refine ⟨⟨T x, h0 x, T y, h0 y, rfl⟩, fun x₀ hx₀ y₀ hy₀ => ?_⟩
  have hx' : wNorm ν (x₀ - T x) ≤ ε := hx₀
  have hy' : wNorm ν (y₀ - T y) ≤ ε := hy₀
  have hD := claim1_nonneg ν hν (T x - T y)
  rw [← ENNReal.ofReal_add (by linarith) hD]
  refine ENNReal.ofReal_le_ofReal (claim1_le ν hν _ _ (by linarith) fun j => ?_)
  have c1 := claim1_coord ν hν (x₀ - T x) j
  have c2 := claim1_coord ν hν (y₀ - T y) j
  have c3 := claim1_coord ν hν (T x - T y) j
  have hνj := (hν j).le
  have e1 := mul_le_mul_of_nonneg_right hx' hνj
  have e2 := mul_le_mul_of_nonneg_right hy' hνj
  simp only [Pi.sub_apply] at c1 c2 c3 ⊢
  calc |x₀ j - y₀ j| = |(x₀ j - T x j) + (T x j - T y j) - (y₀ j - T y j)| := by ring_nf
    _ ≤ |x₀ j - T x j| + |T x j - T y j| + |y₀ j - T y j| :=
        (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ (2 * ε + wNorm ν (T x - T y)) * ν j := by nlinarith
