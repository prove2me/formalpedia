-- Prove2me | solution 1 for SystemSqueeze.Accommodation.no_entry_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T19:28:21.142351+00:00
-- url     : https://prove2.me/submissions/512056c3-0192-4365-81a3-18cb111058a1

import Definitions.hex_41.hex_39.Def_SystemSqueeze_Accommodation_Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SystemSqueeze.Accommodation

/-- §4.2 A, p. 11: in the no-entry subgame the unique price equilibrium is
`P_{C_A} = P_{C_B} = UC/3`, and each firm earns `UC²/9`. -/
theorem _root_.solution (UC : ℝ) (hUC : 0 < UC) (p : NoEntryPrices) :
    (IsNoEntryEq UC p ↔ p.pCA = UC / 3 ∧ p.pCB = UC / 3) ∧
    (IsNoEntryEq UC p → profitA0 UC p = UC ^ 2 / 9 ∧ profitB0 UC p = UC ^ 2 / 9) := by
  classical
  have eqs (hp : IsNoEntryEq UC p) : p.pCA = UC/3 ∧ p.pCB = UC/3 := by
    obtain ⟨ha,hb⟩ := hp
    have h1 := ha ((UC-p.pCB)/2)
    have h2 := hb ((UC-p.pCA)/2)
    dsimp [profitA0,profitB0,qC0] at h1 h2
    have e1 : 2*p.pCA + p.pCB = UC := by
      have hh : (p.pCA - (UC-p.pCB)/2)^2 ≤ 0 := by nlinarith only [h1]
      nlinarith only [sq_nonneg (p.pCA - (UC-p.pCB)/2),hh]
    have e2 : p.pCA + 2*p.pCB = UC := by
      have hh : (p.pCB - (UC-p.pCA)/2)^2 ≤ 0 := by nlinarith only [h2]
      nlinarith only [sq_nonneg (p.pCB - (UC-p.pCA)/2),hh]
    constructor <;> linarith
  constructor
  · refine ⟨eqs,?_⟩
    rintro ⟨ha,hb⟩
    unfold IsNoEntryEq
    constructor
    · intro a
      dsimp [profitA0,qC0]
      rw [ha,hb]
      nlinarith only [sq_nonneg (a-UC/3)]
    · intro b
      dsimp [profitB0,qC0]
      rw [ha,hb]
      nlinarith only [sq_nonneg (b-UC/3)]
  · intro hp
    obtain ⟨ha,hb⟩ := eqs hp
    constructor <;> simp only [profitA0,profitB0,qC0,ha,hb] <;> ring


end SystemSqueeze.Accommodation
