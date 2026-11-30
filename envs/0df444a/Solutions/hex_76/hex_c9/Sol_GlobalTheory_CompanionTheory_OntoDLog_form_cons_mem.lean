-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OntoDLog.form_cons_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:45:56.816301+00:00
-- url     : https://prove2.me/submissions/16fa552a-5de4-46e3-8427-8edb58027926

import Mathlib
import Definitions.hex_e8.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormLaws
import Definitions.hex_a5.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormConsEqSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoDLog
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
namespace GlobalTheory.CompanionTheory.OntoDLog
theorem _root_.solution {a : ℕ} (f h : A) (g : Fin a → A) :
    form K h (Fin.cons f g : Fin (a + 1) → A) ∈ relOm K (Ideal.span {f}) (a + 1) := by
  apply Submodule.subset_span
  exact ⟨h, Fin.cons f g, Or.inr ⟨0, by rw [Fin.cons_zero]; exact Ideal.mem_span_singleton_self f⟩, rfl⟩
end GlobalTheory.CompanionTheory.OntoDLog
