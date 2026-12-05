-- Prove2me | solution 1 for GlobalTheory.SteepSpan.word_mem_filt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:35:21.708803+00:00
-- url     : https://prove2.me/submissions/31f12570-d223-4fbf-9d46-757906c6faef

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_83.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratedModuleFiltrationExhaustive
import Theorems.hex_d3.hex_e5.Thm_GlobalTheory_SteepMult_phiN_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepSpan
variable {R S : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
theorem solution (act : Mat R S →ₗ[ℂ] Module.End ℂ V) (N : Submodule ℂ V) {k : ℕ} (g : Fin k → NC R S)
    {n : V} (hn : n ∈ N) : word act g n ∈ filt act N k := by
  classical
  refine le_iSup (fun j : Fin (k + 1) => LinearMap.range (phiN act N j)) (Fin.last k) ?_
  refine ⟨(Pi.single g ⟨n, hn⟩ : (Fin k → NC R S) → N), ?_⟩
  change phiN act N k _ = _
  rw [phiN_apply, Finset.sum_eq_single g]
  · simp
  · intro h _ hne
    simp [Pi.single_eq_of_ne hne]
  · simp
