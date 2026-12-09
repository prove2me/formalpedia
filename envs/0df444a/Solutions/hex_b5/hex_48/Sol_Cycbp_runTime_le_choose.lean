-- Prove2me | solution 1 for Cycbp.runTime_le_choose
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:45:55.58802+00:00
-- url     : https://prove2.me/submissions/72b3d1ea-c746-42c4-bca8-900ea3615302

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

/-- τ_k(G) ≤ t as soon as `G_t = G_{t+1}`. -/
theorem runTime_le {k : ℕ} {G : SimpleGraph V} {t : ℕ}
    (h : proc k G t = proc k G (t + 1)) : runTime k G ≤ t :=
  Nat.sInf_le h

end Cycbp

open Cycbp
universe u

theorem solution {V : Type u} [Fintype V] (k : ℕ) (H : SimpleGraph V) :
    runTime k H ≤ (Fintype.card V).choose 2 := by
  classical
  have key : ∀ i, i ≤ runTime k H → i ≤ (proc k H i).edgeFinset.card := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih =>
      intro hi
      have hne : proc k H i ≠ proc k H (i + 1) := by
        intro h
        have := runTime_le h
        omega
      have hlt : proc k H i < proc k H (i + 1) :=
        lt_of_le_of_ne (proc_mono k H (Nat.le_succ i)) hne
      have hss := SimpleGraph.edgeFinset_ssubset_edgeFinset.mpr hlt
      have := Finset.card_lt_card hss
      have := ih (by omega)
      omega
  exact le_trans (key _ le_rfl) (SimpleGraph.card_edgeFinset_le_card_choose_two)
