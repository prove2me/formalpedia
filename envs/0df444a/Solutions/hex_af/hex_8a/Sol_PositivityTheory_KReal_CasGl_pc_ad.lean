-- Prove2me | solution 1 for PositivityTheory.KReal.CasGl.pc_ad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:29:48.157056+00:00
-- url     : https://prove2.me/submissions/a8e08ca1-d7ef-414f-b2bb-25d665309db5

import Definitions.hex_2a.hex_c6.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreCas
import Definitions.hex_7d.hex_28.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreCyc
import Definitions.hex_4b.hex_23.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreCasGl
import Theorems.hex_ab.hex_15.Thm_PositivityTheory_KReal_CasGl_sb_iff
import Theorems.hex_a8.hex_9d.Thm_PositivityTheory_KReal_CasGl_Eab_mul_apply
import Theorems.hex_b6.hex_79.Thm_PositivityTheory_KReal_CasGl_mul_Eab_apply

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
open PositivityTheory.KReal.CasGl
variable {r s : ℕ}
namespace PositivityTheory.KReal.CasGl
theorem _root_.solution {a b : Ix r s} (h : sameBlock a b) {Z : Mat r s} (hZ : IsPC Z) :
    IsPC (Eab a b * Z - Z * Eab a b) := by
  intro e f hef
  have hb : ∀ x y, x.isLeft = y.isLeft → Z x y = 0 := fun x y hxy => hZ x y ((sb_iff x y).mpr hxy)
  rw [sb_iff] at h hef
  rw [Matrix.sub_apply, Eab_mul_apply, mul_Eab_apply]
  by_cases h1 : e = a <;> by_cases h2 : f = b
  · rw [if_pos h1, if_pos h2, hb b f (by rw [← h2]), hb e a (by rw [h1]), sub_zero]
  · rw [if_pos h1, if_neg h2, hb b f (by rw [← h, ← h1, hef]), sub_zero]
  · rw [if_neg h1, if_pos h2, hb e a (by rw [hef, h2, ← h]), sub_zero]
  · rw [if_neg h1, if_neg h2, sub_zero]
end PositivityTheory.KReal.CasGl
