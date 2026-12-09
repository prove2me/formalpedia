-- Prove2me | solution 1 for Cycbp.short_k
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:34:08.422+00:00
-- url     : https://prove2.me/submissions/fb7da712-eebf-4fd1-b754-29234d8ee078

import Definitions.hex_fc.hex_47.Def_Cycbp_Far
import Theorems.hex_32.hex_2a.Thm_Cycbp_caseB
import Theorems.hex_7a.hex_5e.Thm_Cycbp_PP1_adj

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

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {k : ℕ}

theorem proc_proc {V : Type u} (k : ℕ) (G : SimpleGraph V) (a b : ℕ) :
    proc k (proc k G a) b = proc k G (b + a) := by
  unfold proc; rw [Function.iterate_add_apply]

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
open SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
universe u
variable {V : Type u} {k : ℕ}

/-- **(a)** `d = k`: the ends of `P_{k+1}` are adjacent in round `h + 1` (Theorem "a cycle with a
vertex attached", case (B), applied to `P_{k+1}^1 ⊇ C_k + pendant`). -/
theorem solution (hk5 : 5 ≤ k) (hko : k % 2 = 1) :
    (PP k (k + 1) ((k + 1) / 2)).Adj ⟨0, by omega⟩ ⟨k, by omega⟩ := by
  have hk : 0 < k := by omega
  let c : Fin k → Fin (k + 1) := Fin.castSucc
  have hc : Function.Injective c := Fin.castSucc_injective k
  have cval : ∀ x : ℤ, ((cyc hk c x).val : ℤ) = x % k := fun x => cv_val hk x
  -- the cycle 0, 1, …, k-1, 0 lies in P_{k+1}^1
  have hcyc : CycOf hk c (PP k (k + 1) 1) := by
    intro x
    rw [PP1_adj (by omega)]
    have e1 := cval x
    have e2 := cval (x + 1)
    have h0 := Int.emod_nonneg x (show (k : ℤ) ≠ 0 by omega)
    have h1 := Int.emod_lt_of_pos x (show (0 : ℤ) < k by omega)
    have h2 : (x + 1) % k = (x % k + 1) % k := by
      rw [Int.add_emod, Int.emod_eq_of_lt (a := 1) (by omega) (by omega)]
    rcases (by omega : x % k + 1 < k ∨ x % k + 1 = k) with h | h
    · rw [Int.emod_eq_of_lt (by omega) h] at h2; omega
    · rw [h, Int.emod_self] at h2; omega
  have hoff : Off c ⟨k, by omega⟩ := fun i e => by
    have := congrArg Fin.val e; simp [c] at this; omega
  have hlast : cyc hk c ((k : ℤ) - 1) = ⟨k - 1, by omega⟩ := by
    apply Fin.ext; have := cval ((k : ℤ) - 1)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at this
    show (cyc hk c ((k : ℤ) - 1)).val = k - 1
    omega
  have hland : Land hk (c := c) (H := PP k (k + 1) 1) ⟨k, by omega⟩ 1 ((k : ℤ) - 1) := by
    refine ⟨le_rfl, by omega, fun t => if t = 0 then ⟨k, by omega⟩ else cyc hk c ((k : ℤ) - 1), ?_,
      fun t ht => by simp only [show t = 0 by omega, ite_true]; exact hoff⟩
    exact { pos := by omega
            start := rfl
            stop := rfl
            adj := fun t ht => by
              simp only [show t = 0 by omega, ite_true, show (0 + 1 = 0) = False by simp, ite_false]
              rw [hlast]
              exact proc_mono k _ (Nat.zero_le 1) (pathGraph_adj.mpr (Or.inr (by simp only; omega)))
            inj := fun i j hi hj e => by
              rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
                rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
              · rfl
              · simp at e; exact absurd e.symm (hoff.ne hk _)
              · simp at e; exact absurd e (hoff.ne hk _)
              · rfl }
  have := caseB hk hc hcyc hk5 hko hoff hland 0
  have e0 : cyc hk c 0 = ⟨0, by omega⟩ := by
    apply Fin.ext; have := cval 0; rw [Int.zero_emod] at this
    show (cyc hk c 0).val = 0
    omega
  rw [e0, PP, proc_proc, show (k - 1) / 2 + 1 = (k + 1) / 2 by omega] at this
  exact this.symm
