-- Prove2me | solution 1 for GlobalTheory.T.relative_forms_map_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:31:55.573844+00:00
-- url     : https://prove2.me/submissions/0667e1e3-45a1-48ef-b403-a9ad3767de04

import Mathlib
import Definitions.hex_83.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativeFormsMapMemSpan
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_f9.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativeFormsMapMemSpanStatement
import Theorems.hex_25.hex_0e.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSub_relOm_image_mem_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K : Type} [Field K] {n d : ℕ} (S : Finset (Fin d)) (a : ℕ) (ω : Om K (R0 K n d S) a), ω ∈ relOm K (I0 n K S) a → omMap (incl le_top) a ω ∈ Submodule.span K {w : Om K (Lr K n d) a | ∃ (g : Gam n d) (D : {D : Finset (E n d) // D.card = a}), good g D.1 ∧ Tset g D.1 ⊆ S ∧ w = monW K g D} := by
  first | exact @GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.relOm_image_mem_span | exact GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.relOm_image_mem_span | (intros; apply GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.relOm_image_mem_span <;> assumption)
end _root_.GlobalTheory.T
