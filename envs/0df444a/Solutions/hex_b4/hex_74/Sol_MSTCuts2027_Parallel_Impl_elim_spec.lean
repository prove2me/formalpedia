-- Prove2me | solution 1 for MSTCuts2027.Parallel.Impl.elim_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:15:23.336474+00:00
-- url     : https://prove2.me/submissions/6f87f529-be90-4146-9db7-63ac5ab0fe59

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants

open MSTCuts2027.Parallel Prog

theorem solution : ∀ (n : ℕ) (P : Oracle ℝ n) (σ : Store ℝ) (x u v p dest : ℕ),
    IsReady n σ → x < n → u < n → v < n → p + n ≤ wordBound n → dest ≤ wordBound n →
    ∃ o, Halts (machine P) algorithms Prog.pElim
        [(x : ℤ), (u : ℤ), (v : ℤ), (p : ℤ), (dest : ℤ)] σ o ∧
      o.store = { σ with mem := Function.update σ.mem dest (if (σ.mem (p + x) = 0 ↔ σ.mem (p + u) = 0) then (v : ℤ) else (u : ℤ)) } ∧
      o.reads ⊆ {Loc.word (p + x), Loc.word (p + u)} ∧ o.writes = {Loc.word dest} ∧
      o.work = 2 ∧ o.depth = 2 := by
  intro n P σ x u v p dest hσ hx hu hv hp hd
  have hW : wordBound n = (machine P).wordMax := rfl
  apply spec_of_halts (body := elimBody) rfl
  have hfr : ∀ i (k : ℕ), [(x : ℤ), (u : ℤ), (v : ℤ), (p : ℤ), (dest : ℤ)].getD i 0 = k →
      frame [(x : ℤ), (u : ℤ), (v : ℤ), (p : ℤ), (dest : ℤ)] i = k := fun i k h => h
  set S : Finset Loc := {Loc.word (p + x), Loc.word (p + u)}
  have ev : ∀ (i k : ℕ), frame [(x : ℤ), (u : ℤ), (v : ℤ), (p : ℤ), (dest : ℤ)] i = (k : ℤ) →
      k ≤ wordBound n → EvalTo (machine P) σ (frame [(x : ℤ), (u : ℤ), (v : ℤ), (p : ℤ), (dest : ℤ)])
        (.var i) (k : ℤ) S := fun i k h hk => evalTo_natVar h hk
  have hpx : EvalTo (machine P) σ (frame [(x : ℤ), (u : ℤ), (v : ℤ), (p : ℤ), (dest : ℤ)])
      (.var 3 + .var 0) ((p + x : ℕ) : ℤ) S :=
    evalTo_natAdd (ev 3 p rfl (by omega)) (ev 0 x rfl (by omega)) (by simp [machine]; omega)
  have hpu : EvalTo (machine P) σ (frame [(x : ℤ), (u : ℤ), (v : ℤ), (p : ℤ), (dest : ℤ)])
      (.var 3 + .var 1) ((p + u : ℕ) : ℤ) S :=
    evalTo_natAdd (ev 3 p rfl (by omega)) (ev 1 u rfl (by omega)) (by simp [machine]; omega)
  have r1 := evalTo_read hpx (by simp [machine]; omega) (by simp [S]) (hσ.2 _)
  have r2 := evalTo_read hpu (by simp [machine]; omega) (by simp [S]) (hσ.2 _)
  have z := evalTo_natConst (M := machine P) (σ := σ)
    (vars := frame [(x : ℤ), (u : ℤ), (v : ℤ), (p : ℤ), (dest : ℤ)]) (S := S) 0 (Nat.zero_le _)
  have c := evalTo_eq (evalTo_eq r1 z) (evalTo_eq r2 z)
  refine spec_ite c ?_
  by_cases hc : (σ.mem (p + x) = 0 ↔ σ.mem (p + u) = 0)
  · have : (if (if σ.mem (p + x) = ((0:ℕ):ℤ) then (1:ℤ) else 0) =
        (if σ.mem (p + u) = ((0:ℕ):ℤ) then 1 else 0) then (1:ℤ) else 0) ≠ 0 := by
      simp only [Nat.cast_zero]; by_cases h1 : σ.mem (p + x) = 0 <;> simp_all
    rw [if_pos this]
    refine spec_write (ev 4 dest rfl hd) hd (ev 2 v rfl (by omega)) ?_
    intro r hr r' hr'
    refine ⟨by simp [hc], ?_, rfl, rfl, rfl⟩
    exact Finset.union_subset hr' (hr.trans (by simp))
  · have : ¬ (if (if σ.mem (p + x) = ((0:ℕ):ℤ) then (1:ℤ) else 0) =
        (if σ.mem (p + u) = ((0:ℕ):ℤ) then 1 else 0) then (1:ℤ) else 0) ≠ 0 := by
      simp only [Nat.cast_zero]; by_cases h1 : σ.mem (p + x) = 0 <;> simp_all
    rw [if_neg this]
    refine spec_write (ev 4 dest rfl hd) hd (ev 1 u rfl (by omega)) ?_
    intro r hr r' hr'
    refine ⟨by simp [hc], ?_, rfl, rfl, rfl⟩
    exact Finset.union_subset hr' (hr.trans (by simp))
