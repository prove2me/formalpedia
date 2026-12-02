-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NullFr.exists_gl_gD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T16:58:09.679527+00:00
-- url     : https://prove2.me/submissions/a879d66c-eaf0-4d16-aa20-274a166ed1b1

import Mathlib
import Definitions.hex_42.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFieldIdemOne
import Definitions.hex_fd.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGlGD
import Theorems.hex_5d.hex_c7.Thm_GlobalTheory_CompanionTheory_NullFr_gD_mul_gD
import Theorems.hex_18.hex_8a.Thm_GlobalTheory_CompanionTheory_NullFr_gD_one
import Theorems.hex_0a.hex_95.Thm_GlobalTheory_CompanionTheory_NullFr_det_gD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter GlobalTheory.CompanionTheory.NullFr
open scoped NNReal ENNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NullFr
namespace GlobalTheory.CompanionTheory.NullFr
theorem _root_.solution : ∀ {A : Type} [CommRing A] {t : ℕ} (i : Fin t) (u : Aˣ),
    ∃ g : GL (Fin t) A, g.1 = gD i (u : A) ∧ Matrix.GeneralLinearGroup.det g = u := by
  intro A _ t i u
  refine ⟨⟨GlobalTheory.CompanionTheory.NullFr.gD i (u : A), GlobalTheory.CompanionTheory.NullFr.gD i ((u⁻¹ : Aˣ) : A), ?_, ?_⟩, rfl, ?_⟩
  · rw [GlobalTheory.CompanionTheory.NullFr.gD_mul_gD, Units.mul_inv, GlobalTheory.CompanionTheory.NullFr.gD_one]
  · rw [GlobalTheory.CompanionTheory.NullFr.gD_mul_gD, Units.inv_mul, GlobalTheory.CompanionTheory.NullFr.gD_one]
  · ext
    rw [Matrix.GeneralLinearGroup.val_det_apply]
    exact GlobalTheory.CompanionTheory.NullFr.det_gD i (u : A)
end GlobalTheory.CompanionTheory.NullFr
