-- Prove2me | solution 1 for ProperEqExtensive.Sec2.epsEq_mono
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:08:04.330063+00:00
-- url     : https://prove2.me/submissions/17144bcd-3980-4ccd-9616-cabf42cf36ca

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem epsEq_mono' {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (ε ε' : ℝ) (hεε' : ε ≤ ε') (π : ∀ j, S j → ℝ) :
    (G.IsEpsProperEq ε π → G.IsEpsProperEq ε' π) ∧
      (G.IsEpsPerfectEq ε π → G.IsEpsPerfectEq ε' π) := by
  refine ⟨fun h i => ⟨(h i).1, fun a b hlt => ?_⟩, fun h i => ⟨(h i).1, fun a b hlt => ?_⟩⟩
  · calc π i a ≤ ε * π i b := (h i).2 a b hlt
      _ ≤ ε' * π i b := mul_le_mul_of_nonneg_right hεε' ((h i).1.1 b).le
  · exact ((h i).2 a b hlt).trans hεε'

end ProperEqExtensive.Sec2

open ProperEqExtensive in
theorem solution {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (ε ε' : ℝ) (hεε' : ε ≤ ε') (π : ∀ j, S j → ℝ) :
    (G.IsEpsProperEq ε π → G.IsEpsProperEq ε' π) ∧
      (G.IsEpsPerfectEq ε π → G.IsEpsPerfectEq ε' π) :=
  ProperEqExtensive.Sec2.epsEq_mono' G ε ε' hεε' π
