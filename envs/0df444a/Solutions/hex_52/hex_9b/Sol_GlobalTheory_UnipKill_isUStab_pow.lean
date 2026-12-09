-- Prove2me | solution 1 for GlobalTheory.UnipKill.isUStab_pow
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T16:26:51.943888+00:00
-- url     : https://prove2.me/submissions/c89d9f70-ae5c-4ada-afd9-0ddf4b019f64

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD

theorem us_mul_aux {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
    {G : Matrix (Fin N) (Fin N) E} {Λ : Submodule (𝓞 E) (Fin N → E)} {g g' : GL (Fin N) E}
    (hg : IsUStab G Λ g) (hg' : IsUStab G Λ g') : IsUStab G Λ (g * g') := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · rw [Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hg.1, hg'.1]
  · rw [Units.val_mul, ← Matrix.mulVec_mulVec, ← hg.2, ← hg'.2]

theorem us_one_aux {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
    (G : Matrix (Fin N) (Fin N) E) (Λ : Submodule (𝓞 E) (Fin N → E)) :
    IsUStab G Λ (1 : GL (Fin N) E) := by
  simp [IsUStab]

theorem solution {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
    {G : Matrix (Fin N) (Fin N) E} {Λ : Submodule (𝓞 E) (Fin N → E)} {g : GL (Fin N) E}
    (hg : IsUStab G Λ g) (n : ℕ) : IsUStab G Λ (g ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact us_one_aux G Λ
  | succ n ih => rw [pow_succ]; exact us_mul_aux ih hg
