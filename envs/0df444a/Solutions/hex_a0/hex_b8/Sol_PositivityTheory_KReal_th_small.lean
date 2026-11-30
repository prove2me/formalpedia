-- Prove2me | solution 1 for PositivityTheory.KReal.th_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:34:44.659144+00:00
-- url     : https://prove2.me/submissions/817f783c-8aa4-4a50-989c-caee5b562ccd

import Definitions.hex_25.hex_d8.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreHarm
import Definitions.hex_03.hex_db.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreSplit
import Theorems.hex_85.hex_48.Thm_PositivityTheory_KReal_charSplit
import Theorems.hex_d8.hex_1b.Thm_PositivityTheory_KReal_polChi_small
import Theorems.hex_7c.hex_46.Thm_PositivityTheory_KReal_homogeneous_stable_first_action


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
theorem _root_.solution (c : ℂ) (c0 : ℚ) (hc : c = c0) (d : ℕ)
    (hd : (d : ℚ) < degW (cPair r s) (fun _ : Ix p q => c0)) {g : Pol p q r s}
    (hg : g ∈ homog (Ix p q × Ix r s) d) : thMkC p q r s c g = 0 := by
  obtain ⟨e, ⟨he, hχ⟩, h⟩ := charSplit c c0 hc d _ le_rfl (homogeneous_stable_first_action d) ⟨g, hg, rfl⟩
  rw [← h, polChi_small c c0 hc d hd he hχ, map_zero]
end PositivityTheory.KReal
