-- Prove2me | solution 2 for ReciprocityTheory.Ty.Fin.mem_cj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:44.779051+00:00
-- url     : https://prove2.me/submissions/3b66947c-2b80-4b9d-b2e0-4997d770cad0

import Mathlib
import Definitions.hex_3a.hex_4f.Def_Formalism_PadicSubsetSums_CentralIdempotents_HCDisjointO
import Definitions.hex_de.hex_3c.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_FiniteDimensionalHcSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial CategoryTheory
open Formalism.IrreducibleCountingLemmas.TYPES hiding zIdem IsCuspidal
noncomputable section
open ReciprocityTheory ReciprocityTheory.Ty ReciprocityTheory.Ty.Fin
variable {Γ : Type} [Group Γ]
theorem solution {x h : Γ} {B : Subgroup Γ} : h ∈ cj x B ↔ x * h * x⁻¹ ∈ B := by 
  exact Iff.rfl
