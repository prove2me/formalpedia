-- Prove2me | solution 1 for GlobalTheory.TorsionForm.StrNConj.genProd_insert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:57:55.079246+00:00
-- url     : https://prove2.me/submissions/665c617a-5b48-4b9e-9ccd-7055a449ea1f

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapCompStatement
import Definitions.hex_52.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOneStatement
import Definitions.hex_46.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiberConjugationStripInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.StrNConj
namespace GlobalTheory.TorsionForm.StrNConj
theorem _root_.solution {m : ℕ} (φ : Matrix (Fin m) (Fin m) ℂ) (i : Fin m) (T : Finset (Fin m))
    (h : ∀ x ∈ T, i < x) : genProd φ (insert i T) = ∑ k, φ i k • wedge k (genProd φ T) := by
  have hi : i ∉ T := fun h' => lt_irrefl _ (h i h')
  unfold genProd
  rw [Finset.sort_insert (· ≤ ·) (fun b hb => (h b hb).le) hi]
  rfl
end GlobalTheory.TorsionForm.StrNConj
