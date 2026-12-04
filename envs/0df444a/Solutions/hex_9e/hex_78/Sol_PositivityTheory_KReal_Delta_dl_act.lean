-- Prove2me | solution 1 for PositivityTheory.KReal.Delta.dl_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:32:40.92048+00:00
-- url     : https://prove2.me/submissions/cfd5d406-a0cc-436c-8fb4-e85ffde22bd9

import Definitions.hex_d0.hex_af.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDefs
import Definitions.hex_99.hex_52.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDelta
import Theorems.hex_db.hex_65.Thm_PositivityTheory_KReal_Delta_sumL
import Theorems.hex_13.hex_0f.Thm_PositivityTheory_KReal_Delta_sumR
import Theorems.hex_99.hex_78.Thm_PositivityTheory_KReal_Delta_dl_unit
import Theorems.hex_0f.hex_37.Thm_PositivityTheory_KReal_Delta_eq_sum_units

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
theorem _root_.solution (Z : Mat p q) (f : Pol p q r s) :
    dl p q r s (fockAct1 p q r s Z f) =
      (fockAct1 p q r 0 Z).rTensor _ (dl p q r s f) + (fockAct1 p q 0 s Z).lTensor _ (dl p q r s f) := by
  rw [eq_sum_units Z]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, sumL, sumR, dl_unit,
    LinearMap.rTensor_smul, LinearMap.lTensor_smul, smul_add, Finset.sum_add_distrib]
end PositivityTheory.KReal.Delta
