-- Prove2me | solution 1 for CEPolytopeHard.Red.polyTime_length
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:36:21.508757+00:00
-- url     : https://prove2.me/submissions/eebd1116-4ec4-4a20-b446-130d2e44086d

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
set_option autoImplicit false
open CookPvsNP
theorem G_step_right_le {Γ : Type} (M : TM Γ) (c : Cfg Γ M.Q) :
    (M.step c).right.length ≤ c.right.length + 1 := by
  unfold TM.step
  split_ifs
  · omega
  · rcases h : M.δ c.state c.head with ⟨q', s', mv⟩
    cases mv with
    | right => simp; omega
    | left =>
      simp only
      cases c.left <;> simp
theorem G_run_right_le {Γ : Type} (M : TM Γ) (c : Cfg Γ M.Q) (n : ℕ) :
    (M.run n c).right.length ≤ c.right.length + n := by
  induction n with
  | zero => simp [TM.run]
  | succ n ih =>
    have h1 : M.run (n+1) c = M.step (M.run n c) := by
      simp only [TM.run]; rw [Function.iterate_succ_apply']
    rw [h1]
    have := G_step_right_le M (M.run n c)
    omega
theorem G_output_le {Γ : Type} (M : TM Γ) (c : Cfg Γ M.Q) :
    (M.output c).length ≤ c.right.length + 1 := by
  unfold TM.output
  rw [List.length_reverse]
  have := List.length_dropWhile_le Option.isNone (c.head :: c.right).reverse
  simp at this ⊢
  omega
theorem G_pow_aux (n k : ℕ) : n - 1 + 1 + (n ^ k + k) ≤ n ^ (k + 2) + (k + 2) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · rcases k with _ | k <;> simp <;> omega
    · simp; omega
  · have h1 : n ^ (k + 2) = n ^ k * n * n := by ring
    have h2 : 1 ≤ n ^ k := Nat.one_le_pow _ _ (by omega)
    rw [h1]
    have a : n ^ k * n * 2 ≤ n ^ k * n * n := Nat.mul_le_mul_left _ h
    have b : 1 * n ≤ n ^ k * n := Nat.mul_le_mul_right _ h2
    have c : n ^ k * 2 ≤ n ^ k * n := Nat.mul_le_mul_left _ h
    omega
theorem solution {Sym₁ Sym₂ : Type} (f : List Sym₁ → List Sym₂)
    (hf : CookPvsNP.PolyTimeComputable f) : ∃ k : ℕ, ∀ x, (f x).length ≤ x.length ^ k + k := by
  obtain ⟨Γ, _, ι₁, ι₂, M, k, hM⟩ := hf
  refine ⟨k + 2, fun x => ?_⟩
  have h2 := (hM x).2
  have hl : (f x).length = (M.output (M.run (x.length ^ k + k) (M.init (x.map ι₁)))).length := by
    rw [h2]; simp
  rw [hl]
  refine le_trans (G_output_le M _) ?_
  have h3 := G_run_right_le M (M.init (x.map ι₁)) (x.length ^ k + k)
  have h4 : (M.init (x.map ι₁)).right.length ≤ x.length - 1 := by
    simp [TM.init]
  have h5 := G_pow_aux x.length k
  omega
