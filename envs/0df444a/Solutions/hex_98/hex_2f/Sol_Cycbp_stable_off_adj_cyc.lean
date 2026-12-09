-- Prove2me | solution 1 for Cycbp.stable_off_adj_cyc
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:38:01.251592+00:00
-- url     : https://prove2.me/submissions/4a02780f-25e3-421d-8eeb-ec4fb1960d69

import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend
import Theorems.hex_00.hex_c0.Thm_Cycbp_nbr_push

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

section Coord

variable {k : ℕ}

theorem cv_of_lt (hk : 0 < k) {x : ℤ} (h0 : 0 ≤ x) (h1 : x < k) : ((cv hk x).val : ℤ) = x := by
  rw [cv_val, Int.emod_eq_of_lt h0 h1]

end Coord

namespace Blk

end Blk

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {k : ℕ}

theorem cv_self (hk : 0 < k) (u : Fin k) : cv hk (u.val : ℤ) = u := by
  apply Fin.ext
  have := cv_of_lt hk (x := (u.val : ℤ)) (by omega) (by omega)
  exact_mod_cast this

end Cycbp

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

section Cyc

variable (hk : 0 < k) {c : Fin k → V} (hc : Function.Injective c)

theorem Off.ne {u : V} (h : Off c u) (x : ℤ) : cyc hk c x ≠ u := h _

variable {G : SimpleGraph V} (hcyc : CycOf hk c G)
include hc hcyc

end Cyc

end Cycbp

open Cycbp
universe u

theorem solution {V : Type u} {k : ℕ} (hk : 0 < k) (hk4 : 4 ≤ k)
    {S : SimpleGraph V} (hst : step k S = S) (hconn : S.Connected) {c : Fin k → V}
    (hc : Function.Injective c) (hcyc : CycOf hk c S) {u : V} (hu : Off c u) :
    ∃ j : ℤ, S.Adj u (cyc hk c j) := by
  let P : V → Prop := fun v => ∃ j : ℤ, v = cyc hk c j ∨ S.Adj v (cyc hk c j)
  have prop : ∀ {a b : V}, S.Adj a b → P a → P b := by
    intro a b hab ⟨j, hj⟩
    by_cases hb : Off c b
    · rcases hj with rfl | hj
      · exact ⟨j, Or.inr hab.symm⟩
      · by_cases ha : Off c a
        · have := nbr_push hk hk4 hc hcyc hb ha hab.symm hj
          rw [hst] at this
          exact ⟨_, Or.inr this⟩
        · simp only [Off, not_forall, not_not] at ha
          obtain ⟨i, hi⟩ := ha
          refine ⟨(i.val : ℤ), Or.inr ?_⟩
          have e : cyc hk c (i.val : ℤ) = a := by unfold cyc; rw [cv_self]; exact hi
          rw [e]; exact hab.symm
    · simp only [Off, not_forall, not_not] at hb
      obtain ⟨i, hi⟩ := hb
      refine ⟨(i.val : ℤ), Or.inl ?_⟩
      unfold cyc; rw [cv_self]; exact hi.symm
  have walkP : ∀ {a b : V} (w : S.Walk a b), P a → P b := by
    intro a b w
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun ha => ih (prop h ha)
  obtain ⟨w⟩ := hconn.preconnected (cyc hk c 0) u
  obtain ⟨j, hj⟩ := walkP w ⟨0, Or.inl rfl⟩
  rcases hj with hj | hj
  · exact absurd hj.symm (hu.ne hk _)
  · exact ⟨j, hj⟩
