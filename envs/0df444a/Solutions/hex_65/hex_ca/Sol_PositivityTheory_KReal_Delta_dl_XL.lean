-- Prove2me | solution 1 for PositivityTheory.KReal.Delta.dl_XL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:53:31.628816+00:00
-- url     : https://prove2.me/submissions/af42ad9c-65b6-4b67-b823-437d41de7ac6

import Definitions.hex_d0.hex_af.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDefs
import Definitions.hex_99.hex_52.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDelta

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
theorem _root_.solution (a : Ix p q) (k : Fin r) :
    dl p q r s (X (a, Sum.inl k)) = (X (a, Sum.inl k) : Pol p q r 0) ⊗ₜ[ℂ] (1 : Pol p q 0 s) := by
  simp [dl, dv]
end PositivityTheory.KReal.Delta
