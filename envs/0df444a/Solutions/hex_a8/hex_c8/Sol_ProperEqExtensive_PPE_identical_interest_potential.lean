-- Prove2me | solution 1 for ProperEqExtensive.PPE.identical_interest_potential
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:34:17.895063+00:00
-- url     : https://prove2.me/submissions/384a06af-e192-4f18-9dae-9b94272e1bb9

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.PPE

open ProperEqExtensive

theorem identical_interest_potential' (Γ : EFG) (h : ∀ i j, Γ.U i = Γ.U j) : Γ.IsPotential := by
  by_cases hn : 0 < Γ.n
  · refine ⟨fun s => Γ.toVGame.toNF.u ⟨0, hn⟩ s, fun i s a => ?_⟩
    simp only [VGame.toNF, EFG.toVGame]
    rw [h i ⟨0, hn⟩]
  · refine ⟨fun _ => 0, fun i => absurd (lt_of_le_of_lt (Nat.zero_le _) i.2) hn⟩

end ProperEqExtensive.PPE

open ProperEqExtensive in
theorem solution (Γ : EFG) (h : ∀ i j, Γ.U i = Γ.U j) : Γ.IsPotential :=
  ProperEqExtensive.PPE.identical_interest_potential' Γ h
