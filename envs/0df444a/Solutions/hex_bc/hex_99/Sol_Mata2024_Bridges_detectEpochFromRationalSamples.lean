-- Prove2me | solution 1 for Mata2024.Bridges.detectEpochFromRationalSamples
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:36:01.397106+00:00
-- url     : https://prove2.me/submissions/76aca6a3-7302-4f7b-ade3-4dabdef03504

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

theorem solution {E : Type} (τ : ℕ → ℝ≥0) (hτ : StrictMono τ)
    (N : ℝ≥0 → ℕ) (hN : ∀ t j, N t = j ↔ τ j ≤ t ∧ t < τ (j+1))
    (J : ℕ → E) (hJ : ∀ j, J (j+1) ≠ J j)
    (n : ℕ) (t : ℝ≥0) :
    let Q (r : ℚ) := min t (Real.toNNReal (r : ℝ))
    τ n ≤ t ↔ ∃ z : Fin (n+1) → ℚ,
      Monotone (fun k => Q (z k)) ∧ ∀ k : Fin n,
        J (N (Q (z k.castSucc))) ≠ J (N (Q (z k.succ))) := by
  dsimp only
  let Q (r : ℚ) := min t (Real.toNNReal (r : ℝ))
  have hMon : Monotone N := by
    intro s u hsu
    by_contra! h
    exact ((hN u (N u)).mp rfl).2.not_ge ((hτ.monotone (by omega)).trans
      (((hN s (N s)).mp rfl).1.trans hsu))
  constructor
  · intro hn
    have hex (k : Fin (n+1)) : ∃ r : ℚ, N (Q r) = k.val := by
      have hk : τ k.val ≤ t := (hτ.monotone (Nat.le_of_lt_succ k.isLt)).trans hn
      have hlt : (τ k.val : ℝ) < (τ (k.val+1) : ℝ) := by
        exact_mod_cast hτ (Nat.lt_succ_self k.val)
      obtain ⟨r,hlo,hhi⟩ := exists_rat_btwn hlt
      have hr : 0 ≤ (r : ℝ) := (τ k.val).coe_nonneg.trans hlo.le
      have hc : ((Real.toNNReal (r : ℝ)) : ℝ) = (r : ℝ) := Real.coe_toNNReal _ hr
      have h1 : τ k.val ≤ Real.toNNReal (r : ℝ) := by
        rw [← NNReal.coe_le_coe,hc]
        exact hlo.le
      have h2 : Real.toNNReal (r : ℝ) < τ (k.val+1) := by
        rw [← NNReal.coe_lt_coe,hc]
        exact hhi
      exact ⟨r,(hN _ _).mpr ⟨le_min hk h1,(min_le_right _ _).trans_lt h2⟩⟩
    choose z hz using hex
    refine ⟨z,?_,?_⟩
    · apply Fin.monotone_iff_le_succ.mpr
      intro k
      have H1 := (hN _ _).mp (hz k.castSucc)
      have H2 := (hN _ _).mp (hz k.succ)
      exact H1.2.le.trans H2.1
    · intro k
      rw [hz,hz]
      exact (hJ k.val).symm
  · rintro ⟨z,hm,hz⟩
    let B (k : Fin (n+1)) := N (Q (z k))
    have hBs : StrictMono B := Fin.strictMono_iff_lt_succ.mpr (fun k =>
      lt_of_le_of_ne (hMon (hm (Fin.castSucc_le_succ k))) (fun e => hz k (congrArg J e)))
    have hbound (k : Fin (n+1)) : k.val ≤ B k := by
      induction k using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ k ih => exact ih.trans_lt (hBs Fin.castSucc_lt_succ)
    have hlast : n ≤ B (Fin.last n) := hbound (Fin.last n)
    exact (hτ.monotone hlast).trans (((hN _ _).mp rfl).1.trans (min_le_left _ _))
