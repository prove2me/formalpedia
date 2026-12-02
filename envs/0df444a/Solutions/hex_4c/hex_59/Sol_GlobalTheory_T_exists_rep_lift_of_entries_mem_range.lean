-- Prove2me | solution 1 for GlobalTheory.T.exists_rep_lift_of_entries_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:37:54.382058+00:00
-- url     : https://prove2.me/submissions/804596a7-71a6-43de-aea9-5f9b877d3f07

import Mathlib
import Definitions.hex_c1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftRepOfEntriesInImage
import Mathlib
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SplitRep
import Definitions.hex_1c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftRepOfEntriesInImageStatement
import Theorems.hex_e8.hex_7d.Thm_GlobalTheory_lift_rep_of_entries_in_image


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k L Γ : Type} [Field k] [Field L] [Group Γ] (f : k →+* L) {b : ℕ} (τ : Γ →* GL (Fin b) L), (∀ g i j, ∃ x, f x = ((τ g : GL (Fin b) L) : Matrix (Fin b) (Fin b) L) i j) → ∃ σ : Γ →* GL (Fin b) k, mapRep f σ = τ := by
  first | exact @GlobalTheory.lift_rep_of_entries_in_image | exact GlobalTheory.lift_rep_of_entries_in_image | (intros; apply GlobalTheory.lift_rep_of_entries_in_image <;> assumption)
end _root_.GlobalTheory.T
