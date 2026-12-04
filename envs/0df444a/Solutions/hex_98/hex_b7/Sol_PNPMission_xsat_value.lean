-- Prove2me | solution 1 for PNPMission.xsat_value
-- status  : ACCEPTED   (prove)
-- author  : @Frank Vega
-- created : 2026-12-03T11:53:46.125151+00:00
-- url     : https://prove2.me/submissions/5461aaa6-4a1c-4516-9a72-134f1a52c75c

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
import Theorems.hex_a3.hex_00.Thm_PNPMission_xsat_gadget_value
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

private theorem neg_lit_val {W : Type*} (σ : W → Bool) (l : W × Bool) :
    litVal σ (negLit l) = !litVal σ l := by
  unfold litVal negLit
  cases σ l.1 <;> cases l.2 <;> rfl

theorem solution {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) (σ : V → Bool) :
    xsatVal Ψ σ = m + xorVal Ψ σ := by
  have h : ∀ i, ((xsatGadgetClauses (Ψ i)).map (orClause σ)).sum = 1 + xorOrClause σ (Ψ i) := by
    intro i
    simp only [xsatGadgetClauses, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      orClause, xorOrClause, neg_lit_val, Nat.add_zero]
    exact PNPMission.xsat_gadget_value _ _ _
  unfold xsatVal xorVal
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib]
  simp
