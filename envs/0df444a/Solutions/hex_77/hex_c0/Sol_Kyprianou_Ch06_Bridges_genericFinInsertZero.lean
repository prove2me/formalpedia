-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.genericFinInsertZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:55:58.178057+00:00
-- url     : https://prove2.me/submissions/f14b00a8-5e36-4833-9149-0600d60aa447

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.ContinuousOn
import Mathlib.Tactic
import Theorems.hex_50.hex_2e.Thm_Kyprianou_Ch06_Bridges_genericDeleteConstSubtype
set_option autoImplicit false
open MeasureTheory ProbabilityTheory

/-- Reinsert a deterministic zero increment into an independent Fin-indexed
family. The nonzero coordinates are reindexed by Fin.succAbove. -/
theorem solution
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] [Zero E]
    (P : Measure Ω) (hprob : P Set.univ = 1)
    (n : Nat) (f : Fin (n + 1) → Ω → E)
    (g : Fin n → Ω → E) (k : Fin (n + 1))
    (hzero : f k = fun _ => 0)
    (hrel : ∀ j : Fin n, f (k.succAbove j) = g j)
    (hInd : ProbabilityTheory.iIndepFun g P) :
    ProbabilityTheory.iIndepFun f P := by
  classical
  let emb : Fin n → {j : Fin (n + 1) // j ≠ k} :=
    fun j => ⟨k.succAbove j, Fin.succAbove_ne k j⟩
  have hinj : Function.Injective emb := by
    intro a b hab
    apply (k.succAboveOrderEmb).injective
    exact congrArg Subtype.val hab
  have hsurj : Function.Surjective emb := by
    intro j
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq j.property
    exact ⟨i, Subtype.ext hi⟩
  let E : Fin n ≃ {j : Fin (n + 1) // j ≠ k} :=
    Equiv.ofBijective emb ⟨hinj, hsurj⟩
  have haway : ProbabilityTheory.iIndepFun
      (fun j : {j : Fin (n + 1) // j ≠ k} => f j.val) P := by
    have hf := hInd.precomp E.symm.injective
    convert hf using 1
    funext j
    have hj : k.succAbove (E.symm j) = j.val := by
      exact congrArg Subtype.val (E.apply_symm_apply j)
    rw [← hj, hrel]
  exact Kyprianou.Ch06.Bridges.genericDeleteConstSubtype P hprob f k hzero haway
