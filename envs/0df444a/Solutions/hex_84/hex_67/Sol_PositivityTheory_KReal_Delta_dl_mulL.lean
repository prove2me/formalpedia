-- Prove2me | solution 1 for PositivityTheory.KReal.Delta.dl_mulL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:58:22.055602+00:00
-- url     : https://prove2.me/submissions/25f645e9-1c84-4ed9-8637-601705854813

import Definitions.hex_d0.hex_af.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDefs
import Definitions.hex_99.hex_52.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDelta
import Theorems.hex_c1.hex_67.Thm_PositivityTheory_KReal_Delta_mulL
import Theorems.hex_65.hex_ca.Thm_PositivityTheory_KReal_Delta_dl_XL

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
theorem _root_.solution (a : Ix p q) (k : Fin r) (f : Pol p q r s) :
    dl p q r s (X (a, Sum.inl k) * f) =
      (LinearMap.mulLeft ℂ (X (a, Sum.inl k) : Pol p q r 0)).rTensor _ (dl p q r s f) := by
  rw [map_mul, dl_XL, mulL]
end PositivityTheory.KReal.Delta
