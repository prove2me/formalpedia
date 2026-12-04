-- Prove2me | solution 1 for GlobalTheory.T.hilbert_schmidt_projection_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:31:19.028748+00:00
-- url     : https://prove2.me/submissions/d301945a-1c00-4888-a0f1-723b249d6541

import Mathlib
import Definitions.hex_41.hex_8e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HilbertSchmidtProjectionBound
import Definitions.hex_99.hex_3f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HsConjTranspose
import Definitions.hex_f0.hex_86.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HilbertSchmidtProjectionBoundStatement
import Theorems.hex_4d.hex_19.Thm_GlobalTheory_CompanionTheory_UGeo_Est_est


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.CompanionTheory.PSubFlag GlobalTheory.CompanionTheory.UGeo
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (A₀ A' : Matrix (Fin n) (Fin n) ℂ) (α β : ℝ) (x : PSub ε A₀) (k : S7.KG ε), IsGrad ε A₀ → IsGrad ε A' → Formalism.REAL.hs (Pm A₀ - Pm A') ≤ 1 / 4 → Formalism.REAL.hs (Pp A₀ - Pp A') ≤ 1 / 4 → 1 ≤ β → β ≤ α → (∀ y : Fin n → ℂ, α * nsq (Pm A' *ᵥ y) + β⁻¹ * nsq (Pz A' *ᵥ y) ≤ nsq (S7.toM ((x : S7.UJ ε) * (k : S7.UJ ε))⁻¹ *ᵥ y)) → Formalism.REAL.hs (S7.toM (x : S7.UJ ε) * Pm A₀) ≤ 4 * n / α ∧ Formalism.REAL.hs (S7.toM (x : S7.UJ ε) * Pz A₀) ≤ 4 * n * β := by
  first | exact @GlobalTheory.CompanionTheory.UGeo.Est.est | exact GlobalTheory.CompanionTheory.UGeo.Est.est | (intros; apply GlobalTheory.CompanionTheory.UGeo.Est.est <;> assumption)
end _root_.GlobalTheory.T
