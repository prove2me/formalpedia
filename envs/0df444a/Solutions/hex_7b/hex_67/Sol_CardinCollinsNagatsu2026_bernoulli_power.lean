-- Prove2me | solution 1 for CardinCollinsNagatsu2026.bernoulli_power
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:35:11.608762+00:00
-- url     : https://prove2.me/submissions/d117d933-2011-4475-9880-108e5f9f12be

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026.Thm0

open CardinCollinsNagatsu2026 Finset

theorem bernoulli_power' (N ℓ : ℕ) :
    bernExp (ι := Unit) (1 / (N : ℝ))
      (fun x => ((if x () then (1 : ℝ) else 0) - 1 / (N : ℝ)) ^ ℓ) = betaCoef N ℓ := by
  unfold bernExp betaCoef
  rw [← Equiv.sum_comp (Equiv.funUnique Unit Bool).symm, Fintype.sum_bool]
  have e1 : ((Equiv.funUnique Unit Bool).symm true) = fun _ => true := rfl
  have e2 : ((Equiv.funUnique Unit Bool).symm false) = fun _ => false := rfl
  rw [e1, e2]
  simp only [Finset.univ_unique, Finset.prod_singleton, ↓reduceIte, Bool.false_eq_true]
  have e3 : (0 - 1 / (N : ℝ)) = -1 / (N : ℝ) := by ring
  rw [e3]

end CardinCollinsNagatsu2026.Thm0

open CardinCollinsNagatsu2026
open Finset

theorem solution (N ℓ : ℕ) :
    bernExp (ι := Unit) (1 / (N : ℝ))
      (fun x => ((if x () then (1 : ℝ) else 0) - 1 / (N : ℝ)) ^ ℓ) = betaCoef N ℓ :=
  Thm0.bernoulli_power' N ℓ
