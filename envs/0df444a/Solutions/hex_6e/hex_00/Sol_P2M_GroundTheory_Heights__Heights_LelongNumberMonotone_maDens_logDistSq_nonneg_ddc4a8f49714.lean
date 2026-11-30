-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LelongNumberMonotone_maDens_logDistSq_nonneg_ddc4a8f49714
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:48:58.193704+00:00
-- url     : https://prove2.me/submissions/b3f33109-2fed-4338-bb23-b248d78d358b

import Mathlib
import Definitions.hex_b8.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StVarLelongAnnulus
import Definitions.hex_41.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRegLogDensNonneg
import Definitions.hex_19.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVarLelongMono
import Theorems.hex_ff.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_FormIntegralPositivity_analyticAt_sheet_3053da288b28
import Theorems.hex_c0.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_RegularizedLogDensityNonneg_hessC_logDistSq_comp_posSemidef_172974f4b321
import Theorems.hex_e7.hex_12.Thm_ReciprocityTheory_AnForm_A_maDens_nonneg_of_posSemidef


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix ComplexSets
noncomputable section
open GroundTheory.Heights₂.Heights.LelongNumberMonotone
variable {n d : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin (d + 1)) (Fin n) ℂ}
namespace GroundTheory.Heights₂.Heights.LelongNumberMonotone
theorem _root_.solution (x z : Fin n → ℂ) (s : (Fin (d + 1) → ℂ) → Fin n → ℂ) (hzx : z ≠ x)
    (hs : IsSheetAt J A z s) :
    0 ≤ ReciprocityTheory.AnForm.maDens (fun _ : Fin (d + 1) => logDistSq x ∘ s) (A *ᵥ z) := by
  have han : AnalyticAt ℂ s (A *ᵥ z) := FormIntegralPositivity.analyticAt_sheet hs
  have hsz : s (A *ᵥ z) = z := by
    obtain ⟨U, -, -, -, h, -⟩ := hs
    exact h
  exact ReciprocityTheory.AnForm.A.maDens_nonneg_of_posSemidef _ _ fun _ =>
    RegularizedLogDensityNonneg.hessC_logDistSq_comp_posSemidef x s _ han (hsz.symm ▸ hzx)
end GroundTheory.Heights₂.Heights.LelongNumberMonotone
