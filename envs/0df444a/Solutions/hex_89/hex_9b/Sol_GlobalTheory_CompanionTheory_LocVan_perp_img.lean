-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocVan.perp_img
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:53:22.586388+00:00
-- url     : https://prove2.me/submissions/28233f93-fb19-4586-8bed-794a8671c612

import Mathlib
import Definitions.hex_6f.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_OnlyIsotropic
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Theorems.hex_28.hex_54.Thm_GlobalTheory_CompanionTheory_LocVan_thC_val
import Theorems.hex_de.hex_2c.Thm_P2M_GlobalTheory_CompanionTheory_LocVan_mem_perp__91388f3142a3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.LocVan
theorem _root_.solution (q : GL (Fin n) ℂ) (W : Submodule ℂ (Fin n → ℂ)) :
    perp (starRingEnd ℂ) (img q W) = img (thC n q) (perp (starRingEnd ℂ) W) := by
  have hi : ((thC n q)⁻¹ : GL (Fin n) ℂ).val = q.valᴴ := by
    rw [← map_inv, thC_val, inv_inv]
  ext y
  rw [mem_img', mem_perp', mem_perp', hi]
  constructor
  · intro h x hx
    have := h (q.val *ᵥ x) ⟨x, hx, by rw [Matrix.toLin'_apply]⟩
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec] at this
    exact this
  · rintro h _ ⟨x, hx, rfl⟩
    rw [Matrix.toLin'_apply, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
    exact h x hx
end GlobalTheory.CompanionTheory.LocVan
