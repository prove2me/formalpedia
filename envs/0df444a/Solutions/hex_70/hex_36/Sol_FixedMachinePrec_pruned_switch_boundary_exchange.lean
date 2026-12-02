-- Prove2me | solution 1 for FixedMachinePrec.pruned_switch_boundary_exchange
-- status  : ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-02T09:45:15.005325+00:00
-- url     : https://prove2.me/submissions/63915aef-a203-4fef-b37b-b26d2bf306aa

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

import Theorems.hex_c8.hex_27.Thm_FixedMachinePrec_carry_and_prune_keys
import Theorems.hex_49.hex_e4.Thm_FixedMachinePrec_priority_exchange_decreases_encoding

open FixedMachinePrec

private theorem union_mem {N} (s : List (Finset (Fin N))) (x) : x ∈ unionSlots s ↔ ∃ A ∈ s, x ∈ A := by
  unfold unionSlots; induction s with | nil => simp | cons A s ih => simp [ih]


private theorem ranked_index {N} {r : Fin N → ℕ} {l : List (Fin N)} (ol : l.Pairwise (fun x y => r x < r y))
    {x y} (hx : x∈l) (hy : y∈l) (xy : r x < r y) : l.idxOf x < l.idxOf y := by
  have ix := List.idxOf_lt_length_of_mem hx; have iy := List.idxOf_lt_length_of_mem hy
  by_contra! rev
  rcases rev.eq_or_lt with e|lt
  · have ex := List.getElem_idxOf ix; simp only [← e] at ex
    exact xy.ne (congrArg r (ex.symm.trans (List.getElem_idxOf iy)))
  · have h := List.pairwise_iff_getElem.mp ol _ _ iy ix lt
    rw [List.getElem_idxOf,List.getElem_idxOf] at h;exact h.asymm xy

set_option maxHeartbeats 2000000 in
theorem solution {N m : ℕ} (p : Fin N → Fin N → Prop) (rank : Fin N → ℕ) (E X B C : Finset (Fin N)) (inside : X ⊆ E)
    (l h : List (Fin N)) (firstBlock : l.toFinset = E \ C) (lastBlock : h.toFinset = E ∩ C)
    (ol : l.Pairwise (fun x y => rank x < rank y)) (oh : h.Pairwise (fun x y => rank x < rank y))
    (pri : IsPriorityList p E (l++h)) (U : List (Finset (Fin N))) (norm : IsNormalized p m E (l++h) U) :
    let entries := [B,C].filter fun g => (g ∩ X).Nonempty
    let idx := fun x : Fin N => entries.reverse.findIdx (fun g => decide (x∈g))
    let earlier := fun x y => idx y < idx x ∨ idx x = idx y ∧ rank x < rank y
    ∀ a : ℕ, 1 ≤ a → a ≤ U.length → ∀ ρ : List (Finset (Fin N)), IsFullSchedule p m E ρ → ρ.take a = U.take a →
    ∀ x ∈ X, ∀ y ∈ ρ.getD (a-1) ∅, a < localTime ρ x →
      (∃ g ∈ entries, x∈g) → (∃ g ∈ entries, y∈g) → earlier x y → ¬ IsFullSchedule p m E (swapJobs ρ x y) := by
  classical
  dsimp only;intro a lo bound ρ feas eq x xx y ya later xq yq smaller
  have hx := inside xx
  have ar : a ≤ ρ.length := by have := congrArg List.length eq;simp only [List.length_take,Nat.min_eq_left bound] at this;omega
  have i : a-1<ρ.length := by omega
  have ym : y∈ρ[a-1] := by simpa [List.getD_eq_getElem?_getD,i] using ya
  have hy : y∈E := (show unionSlots ρ=E from feas.2.2.1) ▸ (union_mem ρ y).mpr ⟨_,List.getElem_mem i,ym⟩
  let entries := [B,C].filter fun g => decide (g∩X).Nonempty
  have retained {z} (hq : ∃ g∈entries, z∈g) : z∈B ∨ z∈C := by
    obtain ⟨g,hg,hz⟩ := hq;rcases List.mem_cons.mp (List.mem_filter.mp hg).1 with rfl|hc;exact Or.inl hz
    obtain rfl := List.mem_singleton.mp hc;exact Or.inr hz
  have lift := (carry_and_prune_keys rank X [] [] [B,C] ∅ 0).2.2.2 x xx y xq yq smaller
  have key (z : Fin N) (hq : ∃ g∈entries,z∈g) : ([B,C].reverse.findIdx fun g => decide (z∈g)) = if z∈C then 0 else 1 := by
    rcases retained hq with hb|hc <;> by_cases cz : z∈C <;> simp_all [List.findIdx_cons]
  simp only [key x xq,key y yq] at lift
  have lm {z} (hz : z∈E) (hn : z∉C) : z∈l := List.mem_toFinset.mp (firstBlock ▸ Finset.mem_sdiff.mpr ⟨hz,hn⟩)
  have rm {z} (hz : z∈E) (hc : z∈C) : z∈h := List.mem_toFinset.mp (lastBlock ▸ Finset.mem_inter.mpr ⟨hz,hc⟩)
  have outside {z} (hc : z∈C) : z∉l := fun h => (Finset.mem_sdiff.mp (firstBlock ▸ List.mem_toFinset.mpr h)).2 hc
  have order : (l++h).idxOf x < (l++h).idxOf y := by
    by_cases xc : x∈C <;> by_cases yc : y∈C
    · have lt : rank x < rank y := by simpa [xc,yc] using lift
      simp only [List.idxOf_append,if_neg (outside xc),if_neg (outside yc)]
      have := ranked_index oh (rm hx xc) (rm hy yc) lt;omega
    · simp [xc,yc] at lift
    · simp only [List.idxOf_append,if_pos (lm hx xc),if_neg (outside yc)]
      have := List.idxOf_lt_length_of_mem (lm hx xc);omega
    · have lt : rank x < rank y := by simpa [xc,yc] using lift
      simpa only [List.idxOf_append,if_pos (lm hx xc),if_pos (lm hy yc)] using ranked_index ol (lm hx xc) (lm hy yc) lt
  intro bad
  exact (not_lt_of_ge (norm.2 _ bad)) (priority_exchange_decreases_encoding m p E (l++h) pri U ρ norm.1 feas a lo bound eq x y ya hx later order)
