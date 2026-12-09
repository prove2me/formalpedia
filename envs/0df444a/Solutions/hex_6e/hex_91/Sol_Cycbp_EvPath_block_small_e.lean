-- Prove2me | solution 1 for Cycbp.EvPath.block_small_e
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:44:05.781198+00:00
-- url     : https://prove2.me/submissions/f36f958e-a694-4b9b-9633-3555d0af68ee

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath
import Theorems.hex_cd.hex_b7.Thm_Cycbp_distribute
import Theorems.hex_62.hex_8f.Thm_Cycbp_EvPath_PP2_of_S2_e

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

end Cycbp

namespace Cycbp

open SimpleGraph

/-- A `k`-path given by vertex positions `g 0, …, g (k−1)` (all `< n`). -/
theorem hasKPath_of_vals {n k : ℕ} {G : SimpleGraph (Fin n)} (g : ℕ → ℕ) (hk : 0 < k)
    (hlt : ∀ t, t < k → g t < n)
    (hadj : ∀ t (h : t + 1 < k), G.Adj ⟨g t, hlt t (by omega)⟩ ⟨g (t + 1), hlt _ h⟩)
    (hinj : ∀ t₁ t₂, t₁ < k → t₂ < k → g t₁ = g t₂ → t₁ = t₂)
    (x y : Fin n) (hx : g 0 = x.val) (hy : g (k - 1) = y.val) : HasKPath G k x y := by
  let f : ℕ → Fin n := fun t => if h : t < k then ⟨g t, hlt t h⟩ else x
  refine IsPathFn.hasKPath (f := f) ⟨hk, ?_, ?_, ?_, ?_⟩
  · simp only [f, hk, dite_true]; ext; exact hx
  · simp only [f, show k - 1 < k by omega, dite_true]; ext; exact hy
  · intro t ht
    simp only [f, show t < k by omega, ht, dite_true]
    exact hadj t ht
  · intro t₁ t₂ h₁ h₂ e
    simp only [f, h₁, h₂, dite_true] at e
    exact hinj t₁ t₂ h₁ h₂ (congrArg Fin.val e)

end Cycbp

namespace Cycbp

open SimpleGraph

namespace EvPath

/-- For even `k ≥ 4`, every odd `e` with `1 ≤ e ≤ 2b + 1` lies in `S_2`. -/
theorem S2_of_odd {k e : ℕ} (hk : 4 ≤ k) (heven : Even k) (hodd : e % 2 = 1)
    (h2 : e ≤ 2 * (k - 1) + 1) : S2 k e := by
  obtain ⟨r, hr⟩ := heven
  by_cases hb : e ≤ k - 1
  · exact ⟨0, (k - 1 + e) / 2, (k - 1 - e) / 2, by omega, by omega, by omega⟩
  · by_cases hb2 : e < 2 * (k - 1)
    · exact ⟨1, (e - 1) / 2, (2 * (k - 1) - 1 - e) / 2, by omega, by omega, by omega⟩
    · refine ⟨2, (e - (k - 1) - 2) / 2, (3 * (k - 1) - 2 - e) / 2, by omega, by omega, by omega⟩

theorem b_odd {k : ℕ} (hk : 4 ≤ k) (heven : Even k) (j : ℕ) : (k - 1) ^ j % 2 = 1 := by
  have h : Odd (k - 1) := by
    obtain ⟨r, hr⟩ := heven
    exact ⟨r - 1, by omega⟩
  exact Nat.odd_iff.mp (h.pow)

end EvPath

end Cycbp

namespace Cycbp.EvPath
end Cycbp.EvPath
open Cycbp Cycbp.EvPath
open SimpleGraph

/-- Odd differences `1 ≤ y − x ≤ (2b+1)·b^{i−2}` are edges of `P_n^i` (even `k`, `i ≥ 2`). -/
theorem solution {k n : ℕ} (hk : 4 ≤ k) (heven : Even k) (hn : 2 * (k - 1) ≤ n) :
    ∀ i, 2 ≤ i → ∀ (x y : Fin n), x.val < y.val → (y.val - x.val) % 2 = 1 →
      y.val - x.val ≤ (2 * (k - 1) + 1) * (k - 1) ^ (i - 2) → (PP k n i).Adj x y := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro x y hxy hodd hd
    simp only [Nat.sub_self, pow_zero, mul_one] at hd
    exact PP2_of_S2_e hk hn hxy (S2_of_odd hk heven hodd hd)
  | succ i hi ih =>
    intro x y hxy hodd hd
    set T := (k - 1) ^ (i - 2) with hT
    have hT1 : 1 ≤ T := Nat.one_le_pow _ _ (by omega)
    have hTodd : T % 2 = 1 := b_odd hk heven _
    have hbodd : (k - 1) % 2 = 1 := by have := b_odd hk heven 1; rwa [pow_one] at this
    have hpow : (k - 1) ^ (i + 1 - 2) = (k - 1) * T := by
      rw [show i + 1 - 2 = (i - 2) + 1 by omega, pow_succ, hT, mul_comm]
    rw [hpow] at hd
    by_cases hsmall : y.val - x.val ≤ (2 * (k - 1) + 1) * T
    · exact proc_mono k _ (by omega) (ih x y hxy hodd hsmall)
    obtain ⟨d, hdd⟩ : ∃ d, d = y.val - x.val := ⟨_, rfl⟩
    obtain ⟨W, hW⟩ : ∃ W, W = (2 * (k - 1) + 1) * T := ⟨_, rfl⟩
    have hWodd : W % 2 = 1 := by
      rw [hW, Nat.mul_mod, hTodd]; omega
    have hWT : T ≤ W := by rw [hW]; exact Nat.le_mul_of_pos_left _ (by omega)
    have hW3 : 2 * (k - 1) + 1 ≤ W := by rw [hW]; exact Nat.le_mul_of_pos_right _ hT1
    set M := (W - 1) / 2 with hM
    have hM2 : 2 * M + 1 = W := by omega
    have hd' : d ≤ (k - 1) * W := by
      rw [hW]; have : (2 * (k - 1) + 1) * ((k - 1) * T) = (k - 1) * ((2 * (k - 1) + 1) * T) := by
        ring
      omega
    have hbW : (k - 1) * W = 2 * ((k - 1) * M) + (k - 1) := by rw [← hM2]; ring
    have hdb : k - 1 ≤ d := by omega
    obtain ⟨m, hm⟩ : ∃ m, m = (d - (k - 1)) / 2 := ⟨_, rfl⟩
    have hm2 : 2 * m + (k - 1) = d := by omega
    have hmle : m + 0 ≤ (k - 1) * M := by omega
    obtain ⟨a, c, hac, hsa, -⟩ := distribute M (k - 1) m 0 hmle
    let g : ℕ → ℕ := fun t => x.val + t + 2 * ∑ s ∈ Finset.range t, a s
    have gsucc : ∀ t, g (t + 1) = g t + 1 + 2 * a t := fun t => by
      simp only [g]; rw [Finset.sum_range_succ]; ring
    have gstep : ∀ t, g t < g (t + 1) := fun t => by rw [gsucc]; omega
    have gmono : ∀ t₁ t₂, t₁ < t₂ → g t₁ < g t₂ := by
      intro t₁ t₂ h12
      induction t₂, h12 using Nat.le_induction with
      | base => exact gstep t₁
      | succ t₂ h ihm => exact lt_trans ihm (gstep t₂)
    have gend : g (k - 1) = y.val := by
      simp only [g]; rw [hsa]; omega
    have glt : ∀ t, t < k → g t < n := fun t ht => by
      have := y.isLt
      rcases Nat.lt_or_ge t (k - 1) with h | h
      · have := gmono t (k - 1) h; omega
      · rw [show t = k - 1 by omega, gend]; exact y.isLt
    have hxyne : x ≠ y := fun e => by rw [e] at hxy; omega
    rw [PP, proc_succ]
    refine Or.inr ⟨hxyne, hasKPath_of_vals g (by omega) glt ?_ ?_ x y (by simp [g]) gend⟩
    · intro t ht
      have hat := hac t (by omega)
      refine ih ⟨g t, glt t (by omega)⟩ ⟨g (t + 1), glt _ ht⟩ (gmono t (t + 1) (by omega)) ?_ ?_
      · show (g (t + 1) - g t) % 2 = 1
        rw [gsucc]; omega
      · show g (t + 1) - g t ≤ (2 * (k - 1) + 1) * T
        rw [gsucc, ← hW]; omega
    · intro t₁ t₂ h₁ h₂ e
      rcases lt_trichotomy t₁ t₂ with h | h | h
      · have := gmono t₁ t₂ h; omega
      · exact h
      · have := gmono t₂ t₁ h; omega
