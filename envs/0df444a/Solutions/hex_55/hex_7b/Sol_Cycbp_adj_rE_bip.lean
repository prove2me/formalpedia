-- Prove2me | solution 1 for Cycbp.adj_rE_bip
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:45:02.323882+00:00
-- url     : https://prove2.me/submissions/38073577-daa5-4b62-aa49-188fc8a8f1af

import Definitions.hex_01.hex_09.Def_Cycbp_Extract
import Definitions.hex_fc.hex_47.Def_Cycbp_Far
import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE
import Theorems.hex_82.hex_a2.Thm_Cycbp_topath
import Theorems.hex_f3.hex_ed.Thm_Cycbp_inSig_of_even_gt
import Theorems.hex_55.hex_20.Thm_Cycbp_PP_adj_of_inSig_even
import Theorems.hex_84.hex_6c.Thm_Cycbp_adj_of_short_oddWalk
import Theorems.hex_2c.hex_ad.Thm_Cycbp_farBip_T_le_rE
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.GetD
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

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

variable {V : Type u} {G : SimpleGraph V}

/-- A path walk gives a path function, with values in its support. -/
theorem pathFn_of_walk {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    IsPathFn G (p.length + 1) (fun i => p.getVert i) a b ∧ ∀ i, p.getVert i ∈ p.support := by
  refine ⟨⟨by omega, p.getVert_zero, ?_, ?_, ?_⟩, fun i => p.getVert_mem_support i⟩
  · simp only [Nat.add_sub_cancel]; exact p.getVert_length
  · intro i hi
    exact p.adj_getVert_succ (by omega)
  · intro i j hi hj e
    rw [p.getVert_eq_support_getElem (by omega), p.getVert_eq_support_getElem (by omega)] at e
    exact (hp.support_nodup.getElem_inj_iff).mp e

variable [DecidableEq V]

end Cycbp

namespace Cycbp

/-- For `4 ≤ k` and `2 ≤ n` the truncated argument of `rE` is the integer `2n + k² − 5k`. -/
theorem rE_arg_cast {n k : ℕ} (hk : 4 ≤ k) (hn : 2 ≤ n) :
    ((2 * n + k ^ 2 - 5 * k : ℕ) : ℤ) = 2 * (n : ℤ) + (k : ℤ) ^ 2 - 5 * (k : ℤ) := by
  have h : 5 * k ≤ 2 * n + k ^ 2 := by nlinarith
  push_cast [h]
  ring

end Cycbp

open Cycbp

theorem solution (k : ℕ) (hk : 4 ≤ k) (heven : Even k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V ≤ n → G.Connected → k + 1 ≤ Fintype.card V → 0 < runTime k G →
      ∀ (c : G.Coloring Bool) (x y : V), c x ≠ c y → (proc k G (rE n k)).Adj x y := by
  refine ⟨(k - 1) ^ (2 + (k + (2 * k - 3) + 2) ^ 2), ?_⟩
  intro n hN V _ G hcardn hconn hcard hτ c x y hcxy
  set T := 2 + (k + (2 * k - 3) + 2) ^ 2 with hTdef
  set R := rE n k with hRdef
  have hTR : T ≤ R := farBip_T_le_rE hk (by omega) hN
  have hxy : x ≠ y := fun e => hcxy (by rw [e])
  obtain ⟨p, hp⟩ := hconn.exists_isPath x y
  have hodd : Odd p.length := by
    rw [c.odd_length_iff_not_congr p]
    revert hcxy
    cases c x <;> cases c y <;> simp
  have hlen : p.length < Fintype.card V := hp.length_lt
  by_cases hlong : 2 * (k - 1) ≤ p.length + 1
  · have hf := (pathFn_of_walk p hp).1
    apply topath hf
    have hR1 : 1 ≤ R := by omega
    refine PP_adj_of_inSig_even hk heven hlong hR1 (by simp; omega) ?_
    -- the difference `(k-1)^R - p.length`
    have hn2 : 2 ≤ n := by
      have : 1 ≤ (k - 1) ^ T := Nat.one_le_pow _ _ (by omega)
      have : k - 1 ≤ (k - 1) ^ T := by
        calc k - 1 = (k - 1) ^ 1 := (pow_one _).symm
          _ ≤ (k - 1) ^ T := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hclog : 2 * n + k ^ 2 - 5 * k ≤ (k - 1) ^ R := Nat.le_pow_clog (by omega) _
    have hclogZ : 2 * (n : ℤ) + (k : ℤ) ^ 2 - 5 * (k : ℤ) ≤ ((k : ℤ) - 1) ^ R := by
      rw [← rE_arg_cast hk hn2]
      have : (((k - 1) ^ R : ℕ) : ℤ) = ((k : ℤ) - 1) ^ R := by
        push_cast [show 1 ≤ k by omega]; ring
      rw [← this]
      exact_mod_cast hclog
    have hval : ((⟨p.length + 1 - 1, by omega⟩ : Fin (p.length + 1)).val : ℤ) -
        ((⟨0, by omega⟩ : Fin (p.length + 1)).val : ℤ) = (p.length : ℤ) := by
      simp
    rw [hval]
    have hlenZ : (p.length : ℤ) + 1 ≤ n := by exact_mod_cast (show p.length + 1 ≤ n by omega)
    have hkZ : (4 : ℤ) ≤ k := by exact_mod_cast hk
    have hnZ : (2 : ℤ) ≤ n := by exact_mod_cast hn2
    apply inSig_of_even_gt hk heven
    · have hb : Odd ((k : ℤ) - 1) := by
        obtain ⟨r, hr⟩ := heven
        exact ⟨(r : ℤ) - 1, by rw [hr]; push_cast; ring⟩
      obtain ⟨t, ht⟩ := hb.pow (n := R)
      obtain ⟨j, hj⟩ := hodd
      exact ⟨t - j, by rw [ht, hj]; push_cast; ring⟩
    · nlinarith
  · have hL : p.length ≤ 2 * k - 3 := by omega
    have h := adj_of_short_oddWalk hk heven hconn hcard hτ hxy p hodd hL
    exact (proc_mono k G hTR) h
