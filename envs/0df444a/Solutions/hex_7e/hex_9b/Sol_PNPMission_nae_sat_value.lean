-- Prove2me | solution 1 for PNPMission.nae_sat_value
-- status  : ACCEPTED   (prove)
-- author  : @Frank Vega
-- created : 2026-12-03T11:54:11.332186+00:00
-- url     : https://prove2.me/submissions/53a0982c-7fef-4393-bcbd-c5ba88b5909c

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
import Theorems.hex_a3.hex_00.Thm_PNPMission_xsat_gadget_value
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

private theorem neg_lit_val {W : Type*} (σ : W → Bool) (l : W × Bool) :
    litVal σ (negLit l) = !litVal σ l := by
  unfold litVal negLit
  cases σ l.1 <;> cases l.2 <;> rfl

private theorem pair_val {W : Type*} (τ : W → Bool) (c : Clause W) :
    ((xsatGadgetClauses c).map (orClause τ)).sum = 1 + xorOrClause τ c := by
  simp only [xsatGadgetClauses, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    orClause, xorOrClause, neg_lit_val, Nat.add_zero]
  exact PNPMission.xsat_gadget_value _ _ _

private theorem listXsatVal_eq {W : Type*} (τ : W → Bool) (L : List (Clause W)) :
    listXsatVal τ L = L.length + (L.map (xorOrClause τ)).sum := by
  induction L with
  | nil => simp [listXsatVal]
  | cons c L ih =>
    unfold listXsatVal at ih ⊢
    rw [List.flatMap_cons, List.map_append, List.sum_append, pair_val, ih]
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    ring

theorem solution {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (τ : Target V m → Bool) :
    naeSatVal Φ sg τ = 4 * m + xiVal Φ sg τ := by
  have h : ∀ i, listXsatVal τ (xiBlock Φ sg i) = 4 + xiBlockVal Φ sg τ i := by
    intro i
    rw [listXsatVal_eq]
    rfl
  unfold naeSatVal xiVal
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring
