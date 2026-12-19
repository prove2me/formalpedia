-- Prove2me | solution 1 for ProperEqExtensive.PPE.nash_iff_local_max
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:38:58.888621+00:00
-- url     : https://prove2.me/submissions/0651ccc0-99e9-4a2b-8e09-dd0eb0613f5e

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.PPE

open ProperEqExtensive

theorem nash_iff_local_max' (Γ : EFG) (Φ : (∀ i, ↥((Γ.T i).pure)) → ℝ)
    (hΦ : ∀ (i : Fin Γ.n) (s : ∀ i, ↥((Γ.T i).pure)) (a : ↥((Γ.T i).pure)),
      Γ.toVGame.toNF.u i (Function.update s i a) - Γ.toVGame.toNF.u i s =
        Φ (Function.update s i a) - Φ s)
    (s : ∀ i, ↥((Γ.T i).pure)) :
    (∀ (i : Fin Γ.n) (a : ↥((Γ.T i).pure)),
      Γ.toVGame.toNF.u i (Function.update s i a) ≤ Γ.toVGame.toNF.u i s) ↔
    (∀ (i : Fin Γ.n) (a : ↥((Γ.T i).pure)), Φ (Function.update s i a) ≤ Φ s) := by
  constructor
  · intro h i a; have := hΦ i s a; have := h i a; linarith
  · intro h i a; have := hΦ i s a; have := h i a; linarith

end ProperEqExtensive.PPE

open ProperEqExtensive in
theorem solution (Γ : EFG) (Φ : (∀ i, ↥((Γ.T i).pure)) → ℝ)
    (hΦ : ∀ (i : Fin Γ.n) (s : ∀ i, ↥((Γ.T i).pure)) (a : ↥((Γ.T i).pure)),
      Γ.toVGame.toNF.u i (Function.update s i a) - Γ.toVGame.toNF.u i s =
        Φ (Function.update s i a) - Φ s)
    (s : ∀ i, ↥((Γ.T i).pure)) :
    (∀ (i : Fin Γ.n) (a : ↥((Γ.T i).pure)),
      Γ.toVGame.toNF.u i (Function.update s i a) ≤ Γ.toVGame.toNF.u i s) ↔
    (∀ (i : Fin Γ.n) (a : ↥((Γ.T i).pure)), Φ (Function.update s i a) ≤ Φ s) :=
  ProperEqExtensive.PPE.nash_iff_local_max' Γ Φ hΦ s
