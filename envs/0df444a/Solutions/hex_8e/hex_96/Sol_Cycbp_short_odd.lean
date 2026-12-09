-- Prove2me | solution 1 for Cycbp.short_odd
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:33:25.077411+00:00
-- url     : https://prove2.me/submissions/ace01a10-2e88-460b-99f0-0e57175d8285

import Definitions.hex_fc.hex_47.Def_Cycbp_Far
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath
import Theorems.hex_7a.hex_5e.Thm_Cycbp_PP1_adj
import Theorems.hex_71.hex_27.Thm_Cycbp_PP_rev
import Theorems.hex_9b.hex_65.Thm_Cycbp_path_up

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

/-- A `k`-path of `P_n^1` given by positions whose consecutive differences are `±1` or `±b`. -/
theorem PP1_kpath {k n : ℕ} (hk : 3 ≤ k) (g : ℕ → ℕ) (hlt : ∀ t, t < k → g t < n)
    (hstep : ∀ t, t + 1 < k → (g t + 1 = g (t + 1) ∨ g (t + 1) + 1 = g t ∨
      g t + (k - 1) = g (t + 1) ∨ g (t + 1) + (k - 1) = g t))
    (hinj : ∀ t₁ t₂, t₁ < k → t₂ < k → g t₁ = g t₂ → t₁ = t₂)
    (x y : Fin n) (hx : g 0 = x.val) (hy : g (k - 1) = y.val) : HasKPath (PP k n 1) k x y :=
  hasKPath_of_vals g (by omega) hlt (fun t h => (PP1_adj hk).mpr (hstep t h)) hinj x y hx hy

theorem PP2_of_kpath {k n : ℕ} {x y : Fin n} (hxy : x ≠ y) (h : HasKPath (PP k n 1) k x y) :
    (PP k n 2).Adj x y := by
  rw [PP, proc_succ]
  exact Or.inr ⟨hxy, h⟩

/-- Reflection for edges: `xy ∈ P_n^i` iff `(n−1−y)(n−1−x) ∈ P_n^i`. -/
theorem PP_adj_of_rev {k n i : ℕ} {x y : Fin n} (h : (PP k n i).Adj (Fin.rev y) (Fin.rev x)) :
    (PP k n i).Adj x y := ((PP_rev k n i y x).mp h).symm

end Cycbp

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

/-- **Lemma "difference 3".** `k ≥ 7`, `n ≥ b + 3`, `2 ≤ x ≤ b - 3`: `{x, x+3}` is an edge of `P_n^2`,
by `x‥2, b+2, b+1, 1, 0, b‥x+3`. -/
theorem diff3 (hk7 : 7 ≤ k) {n x : ℕ} (hn : k + 2 ≤ n) (hx2 : 2 ≤ x) (hx : x + 4 ≤ k)
    (a b : Fin n) (ha : a.val = x) (hb : b.val = x + 3) : (PP k n 2).Adj a b := by
  let g : ℕ → ℕ := fun t => if t + 2 ≤ x then x - t else if t + 1 = x then k + 1 else
    if t = x then k else if t = x + 1 then 1 else if t = x + 2 then 0 else k + x + 2 - t
  refine PP2_of_kpath (fun e => by rw [e] at ha; omega) (PP1_kpath (by omega) g ?_ ?_ ?_ a b ?_ ?_)
  · intro t ht; simp only [g]; split_ifs <;> omega
  · intro t ht; simp only [g]; split_ifs <;> omega
  · intro t₁ t₂ h₁ h₂ e; simp only [g] at e; split_ifs at e <;> omega
  · simp only [g]; split_ifs <;> omega
  · simp only [g]; split_ifs <;> omega

theorem ordI_lt {N t : ℕ} (hN : N % 2 = 1) (_h3 : 3 ≤ N) (ht : t < N) : ordI N t < N := by
  unfold ordI; split_ifs <;> omega

theorem ordI_zero {N : ℕ} (h3 : 3 ≤ N) : ordI N 0 = 0 := by
  unfold ordI; split_ifs <;> omega

theorem ordI_last {N : ℕ} (hN : N % 2 = 1) (_h3 : 3 ≤ N) : ordI N (N - 1) = 2 := by
  unfold ordI; split_ifs <;> omega

/-- **Lemma "an ordering".** Consecutive entries differ by 1 or 3. -/
theorem ordI_step {N t : ℕ} (hN : N % 2 = 1) (h3 : 3 ≤ N) (ht : t + 1 < N) :
    ordI N (t + 1) = ordI N t + 1 ∨ ordI N t = ordI N (t + 1) + 1 ∨
      ordI N (t + 1) = ordI N t + 3 ∨ ordI N t = ordI N (t + 1) + 3 := by
  unfold ordI; split_ifs <;> omega

theorem ordI_inj {N t₁ t₂ : ℕ} (hN : N % 2 = 1) (h3 : 3 ≤ N) (h₁ : t₁ < N) (h₂ : t₂ < N)
    (e : ordI N t₁ = ordI N t₂) : t₁ = t₂ := by
  unfold ordI at e; split_ifs at e <;> omega

/-- The pair `{b-2, d}` at odd difference `e = d - b + 2`, `5 ≤ e ≤ b - 1`, is an edge of
`P_{d+1}^2` (case `(S_1)` with room on the left, by reflection). -/
theorem short_S1 (hk7 : 7 ≤ k) (hko : k % 2 = 1) {d : ℕ} (hd0 : k + 2 ≤ d) (hd1 : d + 4 ≤ 2 * k)
    (ho : d % 2 = 1) : (PP k (d + 1) 2).Adj ⟨k - 3, by omega⟩ ⟨d, by omega⟩ := by
  apply PP_adj_of_rev
  have hr1 : Fin.rev (⟨d, by omega⟩ : Fin (d + 1)) = ⟨0, by omega⟩ := Fin.ext (by simp [Fin.rev] <;> omega)
  have hr2 : Fin.rev (⟨k - 3, by omega⟩ : Fin (d + 1)) = ⟨d + 3 - k, by omega⟩ :=
    Fin.ext (by simp [Fin.rev] <;> omega)
  rw [hr1, hr2]
  exact PP2_of_kpath (fun e => by have := congrArg Fin.val e; simp at this; omega)
    (path_up (by omega) (s := 1) (p := (d + 2 - k) / 2) (q := (3 * k - 6 - d) / 2) le_rfl (by omega)
      (by simp only; omega) (by simp only; omega))

end Cycbp

open Cycbp
open SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
universe u
variable {V : Type u} {k : ℕ}

/-- **(c)** `d` odd, `k + 2 ≤ d ≤ 2k - 4` (so `k ≥ 7`): the ends of `P_{d+1}` are adjacent in round 3,
by `0, 1, b+1, b - i_1, …, b - i_N, d` with `N = b - 3`. -/
theorem solution (hk7 : 7 ≤ k) (hko : k % 2 = 1) {d : ℕ} (hd0 : k + 2 ≤ d) (hd1 : d + 4 ≤ 2 * k)
    (ho : d % 2 = 1) : (PP k (d + 1) 3).Adj ⟨0, by omega⟩ ⟨d, by omega⟩ := by
  have hN : (k - 4) % 2 = 1 := by omega
  have hN3 : 3 ≤ k - 4 := by omega
  let g : ℕ → ℕ := fun t => if t = 0 then 0 else if t = 1 then 1 else if t = 2 then k else
    if t < k - 1 then (k - 1) - ordI (k - 4) (t - 3) else d
  have g0 : g 0 = 0 := rfl
  have g1 : g 1 = 1 := rfl
  have g2 : g 2 = k := rfl
  have gm : ∀ t, 3 ≤ t → t < k - 1 → g t = (k - 1) - ordI (k - 4) (t - 3) := fun t h h' => by
    simp only [g, show t ≠ 0 by omega, show t ≠ 1 by omega, show t ≠ 2 by omega, h', ite_true,
      ite_false]
  have gl : g (k - 1) = d := by
    simp only [g, show k - 1 ≠ 0 by omega, show k - 1 ≠ 1 by omega, show k - 1 ≠ 2 by omega,
      lt_irrefl, ite_false]
  have hlt : ∀ t, t < k → g t < d + 1 := by
    intro t ht
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ (3 ≤ t ∧ t < k - 1) ∨ t = k - 1) with
      rfl | rfl | rfl | h | rfl
    · rw [g0]; omega
    · rw [g1]; omega
    · rw [g2]; omega
    · rw [gm t h.1 h.2]; omega
    · rw [gl]; omega
  have P12 : ∀ {a b : Fin (d + 1)}, (PP k (d + 1) 1).Adj a b → (PP k (d + 1) 2).Adj a b :=
    fun h => proc_mono k _ (by omega) h
  have hp : HasKPath (PP k (d + 1) 2) k ⟨0, by omega⟩ ⟨d, by omega⟩ := by
    refine hasKPath_of_vals g (by omega) hlt ?_ ?_ _ _ g0 gl
    · intro t ht
      rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ (3 ≤ t ∧ t + 2 < k) ∨ t + 2 = k) with
        rfl | rfl | rfl | h | h
      · apply P12; rw [PP1_adj (by omega)]; simp only [Nat.zero_add, g0, g1, true_or, or_true] <;> omega
      · apply P12; rw [PP1_adj (by omega)]; simp only [g1, g2, true_or, or_true] <;> omega
      · apply P12; rw [PP1_adj (by omega)]
        simp only [g2, gm 3 le_rfl (by omega), Nat.sub_self, ordI_zero hN3, true_or, or_true] <;> omega
      · simp only [gm t h.1 (by omega), gm (t + 1) (by omega) (by omega)]
        have hs := ordI_step (t := t - 3) hN hN3 (by omega)
        rw [show t - 3 + 1 = t + 1 - 3 by omega] at hs
        have l1 := ordI_lt (t := t - 3) hN hN3 (by omega)
        have l2 := ordI_lt (t := t + 1 - 3) hN hN3 (by omega)
        rcases hs with e | e | e | e
        · apply P12; rw [PP1_adj (by omega)]; simp only; omega
        · apply P12; rw [PP1_adj (by omega)]; simp only; omega
        · exact (diff3 hk7 (by omega) (x := (k - 1) - ordI (k - 4) (t + 1 - 3)) (by omega)
            (by omega) _ _ rfl (by simp only; omega)).symm
        · exact diff3 hk7 (by omega) (x := (k - 1) - ordI (k - 4) (t - 3)) (by omega)
            (by omega) _ _ rfl (by simp only; omega)
      · have e1 : g (t + 1) = d := by rw [show t + 1 = k - 1 by omega]; exact gl
        have e0 : g t = k - 3 := by
          rw [gm t (by omega) (by omega), show t - 3 = k - 4 - 1 by omega, ordI_last hN hN3]; omega
        convert short_S1 hk7 hko hd0 hd1 ho using 2
    · intro t₁ t₂ h₁ h₂ e
      rcases (by omega : t₁ = 0 ∨ t₁ = 1 ∨ t₁ = 2 ∨ (3 ≤ t₁ ∧ t₁ < k - 1) ∨ t₁ = k - 1) with
        rfl | rfl | rfl | a1 | rfl <;>
      rcases (by omega : t₂ = 0 ∨ t₂ = 1 ∨ t₂ = 2 ∨ (3 ≤ t₂ ∧ t₂ < k - 1) ∨ t₂ = k - 1) with
        rfl | rfl | rfl | a2 | rfl <;>
      (try simp only [g0, g1, g2, gl] at e) <;>
      first
        | rfl
        | omega
        | (rw [gm _ a2.1 a2.2] at e; have := ordI_lt (t := t₂ - 3) hN hN3 (by omega); omega)
        | (rw [gm _ a1.1 a1.2] at e; have := ordI_lt (t := t₁ - 3) hN hN3 (by omega); omega)
        | (rw [gm _ a1.1 a1.2, gm _ a2.1 a2.2] at e
           have l1 := ordI_lt (t := t₁ - 3) hN hN3 (by omega)
           have l2 := ordI_lt (t := t₂ - 3) hN hN3 (by omega)
           have := ordI_inj hN hN3 (t₁ := t₁ - 3) (t₂ := t₂ - 3) (by omega) (by omega) (by omega)
           omega)
  rw [show (3 : ℕ) = 2 + 1 from rfl, PP, proc_succ]
  exact Or.inr ⟨fun e => by have := congrArg Fin.val e; simp at this; omega, hp⟩
