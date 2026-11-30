-- Prove2me | solution 1 for GlobalTheory.T.psh_extension_across_closed_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:18:01.1297+00:00
-- url     : https://prove2.me/submissions/1fcfde30-50fa-4619-9744-5fe92e79d4f5

import Mathlib
import Definitions.hex_b4.hex_73.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PshExtensionAcrossClosedDense
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_95.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PshExtensionAcrossClosedDenseStatement
import Theorems.hex_f6.hex_b2.Thm_GlobalTheory_CompanionTheory_AnForm_isPsh_of_dense_compl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas e X) (B : Set X) (Q Q' : LocPot X), IsClosed B → Dense Bᶜ → (∀ x, Q'.U x = Q.U x) → (∀ x, A.SmoothOn (Q'.U x) (Q'.φ x)) → (∀ x, ∀ y ∈ Q.U x, y ∉ B → Q'.φ x y = Q.φ x y) → IsPshOn A Bᶜ Q → IsPsh A Q' := by
  first | exact @GlobalTheory.CompanionTheory.AnForm.isPsh_of_dense_compl | exact GlobalTheory.CompanionTheory.AnForm.isPsh_of_dense_compl | (intros; apply GlobalTheory.CompanionTheory.AnForm.isPsh_of_dense_compl <;> assumption)
end _root_.GlobalTheory.T
