-- Prove2me | solution 1 for GlobalTheory.UnipKill.isUStab_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T16:26:50.606281+00:00
-- url     : https://prove2.me/submissions/aac17974-a2d4-40cd-882a-e015ac55d247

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
    {G : Matrix (Fin N) (Fin N) E} {Λ : Submodule (𝓞 E) (Fin N → E)} {g g' : GL (Fin N) E}
    (hg : IsUStab G Λ g) (hg' : IsUStab G Λ g') : IsUStab G Λ (g * g') := us_mul_aux hg hg'
