-- Prove2me | solution 1 for FoundationsML.MultiClass.erc_sign_flip_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:08:23.457144+00:00
-- url     : https://prove2.me/submissions/a8374105-5d09-427f-a1f5-bec92e47aa96

import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2

open FoundationsML.MultiClass

theorem solution {Z : Type*} {m : ℕ} (G : Set (Z → ℝ)) (S : Fin m → Z)
    (ε : Fin m → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
      sSup ((fun g : Z → ℝ =>
        (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * ε i * g (S i)) '' G)
      = EmpiricalRademacherComplexity G S := by
  unfold EmpiricalRademacherComplexity
  congr 1
  -- b i = true iff ε i = -1; flip σ by xor with b
  let b : Fin m → Bool := fun i => decide (ε i = -1)
  let T : (Fin m → Bool) → (Fin m → Bool) := fun σ i => xor (σ i) (b i)
  have hT : Function.Involutive T := fun σ => funext fun i => by simp [T]
  have hsgn : ∀ σ i, (if σ i then (1 : ℝ) else -1) * ε i = (if T σ i then (1 : ℝ) else -1) := by
    intro σ i
    rcases hε i with h | h
    · have hb : b i = false := by simp [b, h]; norm_num
      simp [T, hb, h]
    · have hb : b i = true := by simp [b, h]
      cases hσ : σ i <;> simp [T, hb, h, hσ]
  calc ∑ σ : Fin m → Bool, sSup ((fun g : Z → ℝ =>
        (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * ε i * g (S i)) '' G)
      = ∑ σ : Fin m → Bool, sSup ((fun g : Z → ℝ =>
        (1 / (m : ℝ)) * ∑ i : Fin m, (if T σ i then (1 : ℝ) else -1) * g (S i)) '' G) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp_rw [hsgn]
    _ = _ := Fintype.sum_bijective T hT.bijective _ _ fun _ => rfl
