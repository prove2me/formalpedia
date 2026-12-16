-- Prove2me | solution 3 for GlobalTheory.PolFan.exists_enum_fin
-- status  : ACCEPTED   (prove)
-- author  : @universai42
-- created : 2026-12-16T14:16:14.275714+00:00
-- url     : https://prove2.me/submissions/4afa922d-89aa-412c-bf8d-0fa9eb5ecc70

import Mathlib.Logic.Embedding.Basic
import Mathlib.Data.Set.Operations

-- Enumerate a predicate on Fin n, keeping injectivity and exact coverage explicit.
private theorem enumCore {n : Nat} (P : Fin n → Prop) :
    ∃ (p : Nat) (e : Fin p → Fin n),
      (∀ ⦃i j⦄, e i = e j → i = j) ∧ (∀ k, P k ↔ ∃ i, e i = k) := by
  induction n with
  | zero =>
    exact ⟨0, id, fun _ _ h => h, fun k => Fin.elim0 k⟩
  | succ n ih =>
    obtain ⟨p, e, inj, cover⟩ := ih (fun i => P i.succ)
    by_cases h : P 0
    · let g : Fin (p+1) → Fin (n+1) := Fin.cases 0 (fun i => (e i).succ)
      refine ⟨p+1, g, ?_, ?_⟩
      · intro i j
        induction i using Fin.cases <;> induction j using Fin.cases
        · exact fun _ => rfl
        · intro eq; exact False.elim (Fin.succ_ne_zero _ eq.symm)
        · intro eq; exact False.elim (Fin.succ_ne_zero _ eq)
        · intro eq; exact congrArg Fin.succ (inj (Fin.succ_inj.mp eq))
      · intro k
        induction k using Fin.cases with
        | zero => exact ⟨fun _ => ⟨0, rfl⟩, fun _ => h⟩
        | succ k =>
          constructor
          · intro hk
            obtain ⟨i, hi⟩ := (cover k).mp hk
            exact ⟨i.succ, congrArg Fin.succ hi⟩
          · rintro ⟨i, hi⟩
            apply (cover k).mpr
            induction i using Fin.cases with
            | zero => exact False.elim (Fin.succ_ne_zero _ hi.symm)
            | succ i => exact ⟨i, Fin.succ_inj.mp hi⟩
    · refine ⟨p, (fun i => (e i).succ), fun _ _ eq => inj (Fin.succ_inj.mp eq), ?_⟩
      intro k
      induction k using Fin.cases with
      | zero =>
        constructor
        · intro hk; exact False.elim (h hk)
        · rintro ⟨i, hi⟩; exact False.elim (Fin.succ_ne_zero _ hi)
      | succ k =>
        rw [cover k]
        exact ⟨fun ⟨i, hi⟩ => ⟨i, congrArg Fin.succ hi⟩,
               fun ⟨i, hi⟩ => ⟨i, Fin.succ_inj.mp hi⟩⟩

theorem solution {n : ℕ} (P : Fin n → Prop) :
    ∃ (p : ℕ) (e : Fin p ↪ Fin n), ∀ k, P k ↔ k ∈ Set.range e := by
  obtain ⟨p, e, inj, cover⟩ := enumCore P
  exact ⟨p, ⟨e, inj⟩, cover⟩
