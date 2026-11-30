-- Prove2me | solution 1 for PositivityTheory.KReal.scalar_of_hw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:55:58.618846+00:00
-- url     : https://prove2.me/submissions/79d50ebd-dad6-4af4-a942-c0af15ad57bc

import Definitions.hex_7d.hex_28.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreCyc
import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLie
import Theorems.hex_20.hex_79.Thm_PositivityTheory_KReal_lie1
import Theorems.hex_e8.hex_da.Thm_PositivityTheory_KReal_adj1
import Theorems.hex_39.hex_5c.Thm_PositivityTheory_KReal_hwK_of_hwSub
import Theorems.hex_84.hex_b7.Thm_PI_FockOneDegW_Core_posC_or
import Theorems.hex_e7.hex_e2.Thm_PositivityTheory_KReal_adjK_of_adjG
import Theorems.hex_42.hex_b8.Thm_PositivityTheory_KReal_glK_of_lie
import Theorems.hex_0f.hex_bf.Thm_PositivityTheory_KReal_low_kill


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
variable {p q r s : ℕ}
namespace PositivityTheory.KReal
theorem _root_.solution {μ : Ix p q → ℚ} (hμ : ∀ a b, sameBlock a b → μ a = μ b) {x : Pol p q r s}
    (hx : x ∈ hwSub (fockAct1 p q r s) μ) (a b : Ix p q) (hab : sameBlock a b) :
    fockAct1 p q r s (Eab a b) x = (if a = b then ((μ a : ℚ) : ℂ) else 0) • x := by
  have hL : IsLie (fvAct1 p q r s) := lie1 p q r s
  have hw : HwK (units (fvAct1 p q r s)) μ (show FV p q r s from x) := hwK_of_hwSub.1 hx
  by_cases h : a = b
  · subst h
    rw [if_pos rfl]
    exact hw.1 a
  · rw [if_neg h, zero_smul]
    rcases PI.FockOneDegW.Core.posC_or a b hab h with h1 | h1
    · exact hw.2 a b h1
    · exact low_kill (adjK_of_adjG (adj1 p q r s)) (glK_of_lie hL) hw h1 (hμ a b hab).symm
end PositivityTheory.KReal
