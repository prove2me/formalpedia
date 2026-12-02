-- Prove2me | solution 1 for PairChargedExchange.nonseparable_shortest_basis_exchange
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-02T15:13:49.716428+00:00
-- url     : https://prove2.me/submissions/0caa19b7-442d-41b8-b252-66f61b96c4fb

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

-- Rows 0,1 label e1; rows 2,3 label e2; 4 and 5 are the starting basis.
theorem solution :
    let vec : Fin 6 → Fin 3 × Fin 3 := fun i => if i<2 then (1,0) else if i<4 then (0,1) else if i=4 then (1,1) else (1,2)
    let basis := fun i j : Fin 6 => (vec i).1 * (vec j).2 ≠ (vec j).1 * (vec i).2
    let charge := fun (incoming : Fin 6) (outgoing : Fin 6) => if incoming.val % 2 = outgoing.val % 2 then (0:ℕ) else 1
    let a := fun i : Fin 2 => (⟨i.val,by omega⟩ : Fin 6)
    let b := fun j : Fin 2 => (⟨2+j.val,by omega⟩ : Fin 6)
    let costs := fun i j : Fin 2 => {k : ℕ | ∃ u v : Fin 6, ({u,v} : Finset (Fin 6)) = {4,5} ∧
      basis u v ∧ (basis (a i) v ∨ basis u (b j)) ∧ basis (a i) (b j) ∧ k=charge (a i) u+charge (b j) v}
    (¬basis 0 1 ∧ ¬basis 2 3 ∧ basis 4 5) ∧
    (∀ i j : Fin 2, ∀ u v : Fin 6, ({u,v} : Finset (Fin 6))={4,5} → basis (a i) v ∧ basis u (b j) ∧ basis (a i) (b j)) ∧
    (∀ i j : Fin 2, IsLeast (costs i j) (if i=j then 1 else 0)) ∧
    ¬∃ f g : Fin 2 → ℤ, ∀ i j : Fin 2, f i+g j = (if i=j then 1 else 0) := by
  dsimp only
  refine ⟨by decide,by decide,?_,?_⟩
  · intro i j
    constructor
    · fin_cases i <;> fin_cases j <;> first | exact ⟨4,5,by decide,by decide,by decide,by decide,by decide⟩ | exact ⟨5,4,by decide,by decide,by decide,by decide,by decide⟩
    · intro k hk; obtain ⟨u,v,eq,_,_,_,rfl⟩ := hk
      revert eq; decide +revert
  · rintro ⟨f,g,h⟩; have a := h 0 0; have b := h 0 1; have c := h 1 0; have d := h 1 1
    norm_num at a b c d; omega
