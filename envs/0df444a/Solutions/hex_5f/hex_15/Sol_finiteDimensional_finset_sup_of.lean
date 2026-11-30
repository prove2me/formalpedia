-- Prove2me | solution 1 for finiteDimensional_finset_sup_of
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:51.84118+00:00
-- url     : https://prove2.me/submissions/e2ef87cf-ae6e-43d8-9c63-7558ce673e08

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Set Metric Filter Topology Complex MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]
theorem _root_.solution {ι' : Type*} (s : Finset ι') (K : ι' → Submodule ℂ E)
    (hK : ∀ t ∈ s, FiniteDimensional ℂ (K t)) :
    FiniteDimensional ℂ ↥(s.sup K : Submodule ℂ E) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; infer_instance
  | insert a s ha ih =>
    rw [Finset.sup_insert]
    haveI := hK a (Finset.mem_insert_self a s)
    haveI := ih fun t ht => hK t (Finset.mem_insert_of_mem ht)
    infer_instance
