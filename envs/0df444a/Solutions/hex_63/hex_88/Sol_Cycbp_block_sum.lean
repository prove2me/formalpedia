-- Prove2me | solution 1 for Cycbp.block_sum
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:02:50.535723+00:00
-- url     : https://prove2.me/submissions/81401c93-780c-49be-9e69-ddd329e5a583

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath
import Theorems.hex_25.hex_2d.Thm_Cycbp_PP2_of_S2

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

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

open Cycbp
open SimpleGraph

/-- **Lemma "building blocks" (1).** For `n ≥ 2b` and `i ≥ 2`, with `T = b^{i−2}`: if `y − x` is a sum
of exactly `T` elements of `S_2`, then `xy` is an edge of `P_n^i`. -/
theorem solution {k n : ℕ} (hk5 : 5 ≤ k) (hodd : k % 2 = 1) (hn : 2 * (k - 1) ≤ n) :
    ∀ i, 2 ≤ i → ∀ (x y : Fin n) (e : ℕ → ℕ), (∀ j, j < (k - 1) ^ (i - 2) → S2 k (e j)) →
      x.val + ∑ j ∈ Finset.range ((k - 1) ^ (i - 2)), e j = y.val → (PP k n i).Adj x y := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro x y e he hsum
    simp only [Nat.sub_self, pow_zero, Finset.sum_range_one] at he hsum
    obtain ⟨s, p, q, -, -, h1⟩ := he 0 one_pos
    have hxy : x.val < y.val := by omega
    exact PP2_of_S2 hk5 hodd hn hxy (by rw [show y.val - x.val = e 0 by omega]; exact he 0 one_pos)
  | succ i hi ih =>
    intro x y e he hsum
    set T := (k - 1) ^ (i - 2) with hT
    have hT1 : 1 ≤ T := Nat.one_le_pow _ _ (by omega)
    have hpow : (k - 1) ^ (i + 1 - 2) = (k - 1) * T := by
      rw [show i + 1 - 2 = (i - 2) + 1 by omega, pow_succ, hT, mul_comm]
    rw [hpow] at he hsum
    have he1 : ∀ j, j < (k - 1) * T → 1 ≤ e j := fun j hj => by
      obtain ⟨_, _, _, -, -, h⟩ := he j hj; exact h
    -- the b + 1 vertices v_t = x + (sum of the first t blocks of T summands)
    let g : ℕ → ℕ := fun t => x.val + ∑ m ∈ Finset.range (t * T), e m
    have gsucc : ∀ t, g (t + 1) = g t + ∑ r ∈ Finset.range T, e (t * T + r) := fun t => by
      simp only [g]
      rw [show (t + 1) * T = t * T + T by ring, Finset.sum_range_add]
      ring
    have block_pos : ∀ t, t < k - 1 → 1 ≤ ∑ r ∈ Finset.range T, e (t * T + r) := fun t ht => by
      have h0 : e (t * T + 0) ≤ ∑ r ∈ Finset.range T, e (t * T + r) :=
        Finset.single_le_sum (f := fun r => e (t * T + r)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr hT1)
      have : t * T + 0 < (k - 1) * T := by
        have := Nat.mul_le_mul_right T (show t + 1 ≤ k - 1 by omega); rw [Nat.succ_mul] at this
        omega
      have := he1 _ this
      omega
    have gmono : ∀ t₁ t₂, t₁ < t₂ → t₂ ≤ k - 1 → g t₁ < g t₂ := by
      intro t₁ t₂ h12 h2
      induction t₂, h12 using Nat.le_induction with
      | base => rw [gsucc]; have := block_pos t₁ (by omega); omega
      | succ t₂ h ih' => rw [gsucc]; have := ih' (by omega); omega
    have gend : g (k - 1) = y.val := hsum
    have glt : ∀ t, t < k → g t < n := fun t ht => by
      have := y.isLt
      rcases Nat.lt_or_ge t (k - 1) with h | h
      · have := gmono t (k - 1) h le_rfl; omega
      · rw [show t = k - 1 by omega, gend]; exact y.isLt
    have hxy : x ≠ y := fun e' => by
      have := gmono 0 (k - 1) (by omega) le_rfl
      simp only [g, zero_mul, Finset.range_zero, Finset.sum_empty, Nat.add_zero] at this
      rw [hsum, e'] at this; omega
    rw [PP, proc_succ]
    refine Or.inr ⟨hxy, hasKPath_of_vals g (by omega) glt ?_ ?_ x y (by simp [g]) gend⟩
    · intro t ht
      refine ih ⟨g t, glt t (by omega)⟩ ⟨g (t + 1), glt _ ht⟩ (fun r => e (t * T + r)) ?_ ?_
      · intro r hr
        apply he
        have := Nat.mul_le_mul_right T (show t + 1 ≤ k - 1 by omega); rw [Nat.succ_mul] at this
        omega
      · show g t + _ = g (t + 1)
        rw [gsucc]
    · intro t₁ t₂ h₁ h₂ e'
      rcases lt_trichotomy t₁ t₂ with h | h | h
      · have := gmono t₁ t₂ h (by omega); omega
      · exact h
      · have := gmono t₂ t₁ h (by omega); omega
