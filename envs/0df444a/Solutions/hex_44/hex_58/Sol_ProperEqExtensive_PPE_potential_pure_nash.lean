-- Prove2me | solution 1 for ProperEqExtensive.PPE.potential_pure_nash
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:27:30.241112+00:00
-- url     : https://prove2.me/submissions/64cf8d2f-3efe-4063-9400-d55679ff7eb7

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_e0.hex_08.Thm_ProperEqExtensive_Sec21_pure_card

namespace ProperEqExtensive.PPE

open ProperEqExtensive

theorem potential_pure_nash' (Γ : EFG) (hΓ : Γ.IsPotential) :
    ∃ s : ∀ i, ↥((Γ.T i).pure), ∀ (i : Fin Γ.n) (a : ↥((Γ.T i).pure)),
      Γ.toVGame.toNF.u i (Function.update s i a) ≤ Γ.toVGame.toNF.u i s := by
  obtain ⟨Φ, hΦ⟩ := hΓ
  have hne : ∀ i, Nonempty ↥((Γ.T i).pure) := fun i => by
    obtain ⟨s, hs⟩ := Finset.card_pos.1 (Sec21.pure_card (Γ.T i)).1
    exact ⟨⟨s, hs⟩⟩
  have : Nonempty (∀ i, ↥((Γ.T i).pure)) := ⟨fun i => (hne i).some⟩
  obtain ⟨s, hs⟩ := Finite.exists_max Φ
  refine ⟨s, fun i a => ?_⟩
  have h1 := hΦ i s a
  have h2 := hs (Function.update s i a)
  linarith

end ProperEqExtensive.PPE

open ProperEqExtensive in
theorem solution (Γ : EFG) (hΓ : Γ.IsPotential) :
    ∃ s : ∀ i, ↥((Γ.T i).pure), ∀ (i : Fin Γ.n) (a : ↥((Γ.T i).pure)),
      Γ.toVGame.toNF.u i (Function.update s i a) ≤ Γ.toVGame.toNF.u i s :=
  ProperEqExtensive.PPE.potential_pure_nash' Γ hΓ
