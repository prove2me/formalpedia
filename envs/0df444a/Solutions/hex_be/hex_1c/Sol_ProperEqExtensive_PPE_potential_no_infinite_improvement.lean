-- Prove2me | solution 1 for ProperEqExtensive.PPE.potential_no_infinite_improvement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:32:02.4025+00:00
-- url     : https://prove2.me/submissions/b48d85bf-7afb-4399-bce3-23af28b1d545

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.PPE

open ProperEqExtensive

theorem potential_no_infinite_improvement' (Γ : EFG) (hΓ : Γ.IsPotential) :
    ¬ ∃ s : ℕ → ∀ i, ↥((Γ.T i).pure), ∀ t, ∃ (i : Fin Γ.n) (a : ↥((Γ.T i).pure)),
      s (t + 1) = Function.update (s t) i a ∧
        Γ.toVGame.toNF.u i (s t) < Γ.toVGame.toNF.u i (s (t + 1)) := by
  rintro ⟨s, hs⟩
  obtain ⟨Φ, hΦ⟩ := hΓ
  have hmono : StrictMono (Φ ∘ s) := by
    refine strictMono_nat_of_lt_succ fun t => ?_
    obtain ⟨i, a, heq, hlt⟩ := hs t
    have h := hΦ i (s t) a
    simp only [Function.comp]
    rw [heq] at hlt ⊢
    convert (show Φ (s t) < Φ (Function.update (s t) i a) by
      have := h; linarith [show Γ.toVGame.toNF.u i (s t) < Γ.toVGame.toNF.u i (Function.update (s t) i a) by convert hlt using 2; congr]) using 2
  have hfin : (Set.range (Φ ∘ s)).Finite :=
    (Set.finite_range Φ).subset (Set.range_comp_subset_range s Φ)
  exact Set.infinite_range_of_injective hmono.injective hfin

end ProperEqExtensive.PPE

open ProperEqExtensive in
theorem solution (Γ : EFG) (hΓ : Γ.IsPotential) :
    ¬ ∃ s : ℕ → ∀ i, ↥((Γ.T i).pure), ∀ t, ∃ (i : Fin Γ.n) (a : ↥((Γ.T i).pure)),
      s (t + 1) = Function.update (s t) i a ∧
        Γ.toVGame.toNF.u i (s t) < Γ.toVGame.toNF.u i (s (t + 1)) :=
  ProperEqExtensive.PPE.potential_no_infinite_improvement' Γ hΓ
