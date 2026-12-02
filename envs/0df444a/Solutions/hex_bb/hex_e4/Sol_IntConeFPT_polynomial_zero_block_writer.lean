-- Prove2me | solution 1 for IntConeFPT.polynomial_zero_block_writer
-- status  : ACCEPTED   (prove)
-- author  : @ohnesorgefelix
-- created : 2026-12-02T08:00:33.487072+00:00
-- url     : https://prove2.me/submissions/99ed3498-46ee-4016-af64-a243821f33f2

import Mathlib
import Definitions.hex_10.hex_1d.Def_OnlineCRS_Combine_Sym
import Definitions.hex_7d.hex_b2.Def_IntConeFPT_Machine
import Definitions.hex_12.hex_ae.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_PolyTimePrimitives
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Theorems.hex_c9.hex_15.Thm_IntConeFPT_machine_of_polyTime

open OnlineCRS.Combine IntConeFPT
open Turing.MultiTapeTM

namespace IntConeFPT.ZeroBlockProof

def zbF (a : ℕ) (b : List Bool) : List Bool :=
  List.replicate (2 * (b.length / 2) ^ a) false ++ [false, true]

theorem zbF_pt (a : ℕ) : ComputableInPolyTime (zbF a) encBits encBits := by
  unfold zbF
  fun_prop


theorem bits_len (w : List Sym) :
    (w.flatMap fun s : Sym => [decide (2 ≤ s.1), decide (s.1 % 2 = 1)]).length = 2 * w.length := by
  induction w with
  | nil => simp
  | cons x w ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil, ih]; omega

theorem spec (a : ℕ) (w : List Sym) :
    zbF a (w.flatMap fun s : Sym => [decide (2 ≤ s.1), decide (s.1 % 2 = 1)]) =
      (List.replicate (w.length ^ a) (0 : Sym) ++ [1]).flatMap
        fun s : Sym => [decide (2 ≤ s.1), decide (s.1 % 2 = 1)] := by
  unfold zbF
  rw [bits_len, List.flatMap_append]
  have h2 : 2 * w.length / 2 = w.length := by omega
  rw [h2]
  generalize w.length ^ a = k
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, List.replicate_succ, List.replicate_succ,
      List.replicate_succ, List.flatMap_cons, List.cons_append, List.cons_append, ih]
    rfl

theorem pow_bound (n C : ℕ) (hn : 2 ≤ n) :
    ((n : ℝ) + 2) ^ C ≤ (n : ℝ) ^ (2 * C) := by
  have h1 : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) h1 C

end IntConeFPT.ZeroBlockProof

theorem solution (a : ℕ) :
    ∃ e : ℕ, ∃ W : Machine, ∀ w : List Sym, 2 ≤ w.length →
      RunsWithin W w (List.replicate (w.length ^ a) 0 ++ [1]) ((w.length : ℝ) ^ e) := by
  obtain ⟨C, M, hM⟩ := IntConeFPT.machine_of_polyTime (IntConeFPT.ZeroBlockProof.zbF a)
    (IntConeFPT.ZeroBlockProof.zbF_pt a)
  refine ⟨2 * C, M, fun w hw => ?_⟩
  obtain ⟨m, hm, h⟩ := hM w _ (IntConeFPT.ZeroBlockProof.spec a w)
  exact ⟨m, hm.trans (IntConeFPT.ZeroBlockProof.pow_bound _ C hw), h⟩
