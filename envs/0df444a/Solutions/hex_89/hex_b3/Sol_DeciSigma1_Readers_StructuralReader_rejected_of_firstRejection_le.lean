-- Prove2me | solution 1 for DeciSigma1.Readers.StructuralReader.rejected_of_firstRejection_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T13:13:30.079672+00:00
-- url     : https://prove2.me/submissions/177728af-f613-4f77-b8c2-2dd43b97fd64

module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Definitions.hex_2e.hex_93.Def_LeanPool_DeciSigma1_Automata_Basic
public import Mathlib.Order.Nat
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Finset.Prod
public import Definitions.hex_7e.hex_a8.Def_LeanPool_DeciSigma1_Readers_Basic
public import Theorems.hex_fa.hex_2d.Thm_DeciSigma1_Readers_Table_runPrefix_add
public import Theorems.hex_7d.hex_8c.Thm_DeciSigma1_Readers_StructuralReader_rejected_along
public import Theorems.hex_1d.hex_52.Thm_DeciSigma1_Readers_StructuralReader_Eligible_liveAlong
public import Theorems.hex_40.hex_f5.Thm_DeciSigma1_Readers_StructuralReader_firstRejection_spec
public import Theorems.hex_27.hex_f6.Thm_DeciSigma1_Automata_mem_wordsUpTo
public import Theorems.hex_df.hex_a5.Thm_DeciSigma1_runFrom_cons
public import Theorems.hex_74.hex_05.Thm_DeciSigma1_runFrom_nil
public import Theorems.hex_b9.hex_a1.Thm_DeciSigma1_runFrom_snoc
attribute [local simp] DeciSigma1.Automata.mem_wordsUpTo
attribute [local simp] DeciSigma1.runFrom_cons
attribute [local simp] DeciSigma1.runFrom_nil
attribute [local simp] DeciSigma1.runFrom_snoc



set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Readers
open DeciSigma1.Automata
variable {α S : Type} {k : ℕ}
open Table
open DeciSigma1.Readers.StructuralReader
variable (M : StructuralReader α S k)
variable {M}
namespace DeciSigma1.Readers.StructuralReader
theorem _root_.solution {W : Fin k → List α} {i : Fin k} {a : ℕ} (h : M.Eligible W i)
    (h1 : M.firstRejection W i ≤ a) (h2 : a ≤ (W i).length) : M.rejected (M.runPrefix W i a) =
        true := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h1
  rw [runPrefix_add]
  exact rejected_along (firstRejection_spec h).2.1 (h.liveAlong _) t (by simp; omega)
end DeciSigma1.Readers.StructuralReader
