-- Prove2me | solution 1 for PositivityTheory.KReal.Delta.dl_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:34:01.358214+00:00
-- url     : https://prove2.me/submissions/ff0ee179-f84f-44d9-bf78-8c7f2d5c34b3

import Definitions.hex_d0.hex_af.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDefs
import Definitions.hex_99.hex_52.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDelta
import Theorems.hex_64.hex_2e.Thm_PositivityTheory_KReal_Delta_dl_omL
import Theorems.hex_5f.hex_ae.Thm_PositivityTheory_KReal_Delta_dl_omR
import Theorems.hex_6a.hex_65.Thm_PositivityTheory_KReal_Delta_act_unit
import Theorems.hex_db.hex_65.Thm_PositivityTheory_KReal_Delta_sumL
import Theorems.hex_13.hex_0f.Thm_PositivityTheory_KReal_Delta_sumR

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
open scoped InnerProductSpace TensorProduct
open PositivityTheory PositivityTheory.KReal
open PositivityTheory.KReal.Delta
variable {p q r s : ℕ}
namespace PositivityTheory.KReal.Delta
theorem _root_.solution (a b : Ix p q) (f : Pol p q r s) :
    dl p q r s (fockAct1 p q r s (Eab a b) f) =
      (fockAct1 p q r 0 (Eab a b)).rTensor _ (dl p q r s f) +
      (fockAct1 p q 0 s (Eab a b)).lTensor _ (dl p q r s f) := by
  rw [act_unit, act_unit, act_unit, sumL, sumR]
  simp only [Fintype.sum_sum_type, LinearMap.add_apply, map_add, LinearMap.sum_apply, map_sum, dl_omL, dl_omR,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add, Fin.sum_univ_zero]
end PositivityTheory.KReal.Delta
