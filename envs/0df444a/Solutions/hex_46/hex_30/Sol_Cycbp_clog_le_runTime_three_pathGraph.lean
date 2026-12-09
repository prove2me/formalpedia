-- Prove2me | solution 1 for Cycbp.clog_le_runTime_three_pathGraph
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:24:02.816766+00:00
-- url     : https://prove2.me/submissions/c54b0585-972b-4cc7-a1fa-6a8e93ae69bf

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC
import Theorems.hex_a5.hex_ac.Thm_Cycbp_k3_path_adj_le
import Theorems.hex_a1.hex_1d.Thm_Cycbp_k3_path_adj_of_le
import Mathlib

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

/-- Once the process repeats a graph it is constant from then on. -/
theorem proc_eq_of_stable {k : ℕ} {G : SimpleGraph V} {i : ℕ}
    (h : proc k G i = proc k G (i + 1)) : ∀ j, i ≤ j → proc k G j = proc k G i := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j _ ih => rw [proc_succ, ih, ← proc_succ, ← h]

/-- On a finite vertex set the process stabilises. -/
theorem exists_proc_stable [Finite V] (k : ℕ) (G : SimpleGraph V) :
    ∃ i, proc k G i = proc k G (i + 1) := by
  by_contra hne
  push Not at hne
  have hsm : StrictMono (proc k G) :=
    strictMono_nat_of_lt_succ fun i =>
      lt_of_le_of_ne (proc_mono k G (Nat.le_succ i)) (hne i)
  have : Finite (SimpleGraph V) := by
    classical
    have := Fintype.ofFinite V
    infer_instance
  exact not_injective_infinite_finite _ hsm.injective

theorem proc_runTime_stable [Finite V] (k : ℕ) (G : SimpleGraph V) :
    proc k G (runTime k G) = proc k G (runTime k G + 1) :=
  Nat.sInf_mem (exists_proc_stable k G)

/-- If `G_t ≠ G_{t+1}` then τ_k(G) > t. -/
theorem lt_runTime [Finite V] {k : ℕ} {G : SimpleGraph V} {t : ℕ}
    (h : proc k G t ≠ proc k G (t + 1)) : t < runTime k G := by
  by_contra hle
  push Not at hle
  exact h (by
    rw [proc_eq_of_stable (proc_runTime_stable k G) t hle,
      proc_eq_of_stable (proc_runTime_stable k G) (t + 1) (by omega)])

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-- A pair absent at time `T` and present at time `t` forces `τ > T`. -/
theorem lt_runTime_of_adj {V : Type u} [Finite V] {k : ℕ} {G : SimpleGraph V} {a b : V} {T t : ℕ}
    (hT : ¬ (proc k G T).Adj a b) (ht : (proc k G t).Adj a b) : T < runTime k G := by
  apply lt_runTime
  intro hst
  rcases le_or_gt T t with h | h
  · exact hT (by rw [← proc_eq_of_stable hst t h]; exact ht)
  · exact hT (proc_mono k G h.le ht)

end Cycbp

open Cycbp
open SimpleGraph

theorem solution (n : ℕ) :
    Nat.clog 2 (n - 1) ≤ runTime 3 (pathGraph n) := by
  rw [Nat.clog_le_iff_le_pow (by norm_num)]
  by_contra hlt
  push Not at hlt
  set τ := runTime 3 (pathGraph n)
  have hp : 0 < 2 ^ τ := by positivity
  have hpn : 0 < 2 ^ n := by positivity
  have hn : 0 < n := by omega
  let a : Fin n := ⟨0, hn⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  have hT : ¬ (proc 3 (pathGraph n) τ).Adj a b := by
    intro h
    have := k3_path_adj_le n τ a b h
    simp [a, b] at this
    omega
  have hbig : n - 1 < 2 ^ n := by
    have := Nat.lt_two_pow_self (n := n)
    omega
  have ht : (proc 3 (pathGraph n) n).Adj a b :=
    k3_path_adj_of_le n n a b (fun e => by
      have := congrArg Fin.val e; simp [a, b] at this; omega)
      (by simp [a, b]) (by simp [a, b]; omega)
  have := lt_runTime_of_adj hT ht
  omega
