-- Prove2me | solution 1 for PositivityTheory.KReal.Delta.dl_omR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:54:45.528988+00:00
-- url     : https://prove2.me/submissions/7e39e3fc-40bb-406a-ad9a-cef858eb5a48

import Definitions.hex_d0.hex_af.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDefs
import Definitions.hex_99.hex_52.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDelta
import Theorems.hex_ed.hex_d4.Thm_PositivityTheory_KReal_Delta_dl_lowR
import Theorems.hex_c7.hex_1a.Thm_PositivityTheory_KReal_Delta_dl_raiR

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
theorem _root_.solution (a b : Ix p q) (k : Fin s) (f : Pol p q r s) :
    dl p q r s (omE (a, Sum.inr k) (b, Sum.inr k) f) =
      (omE ((a, Sum.inr k) : Ln p q 0 s) (b, Sum.inr k)).lTensor _ (dl p q r s f) := by
  simp only [omE, LinearMap.add_apply, Module.End.mul_apply, map_add, dl_raiR, dl_lowR,
    LinearMap.lTensor_add, LinearMap.lTensor_mul]
  by_cases h : a = b
  · subst h
    simp [LinearMap.lTensor_smul, Module.End.one_eq_id, LinearMap.lTensor_id]
  · have h' : ((a, Sum.inr k) : Ln p q r s) ≠ (b, Sum.inr k) := by simp [h]
    have h'' : ((a, Sum.inr k) : Ln p q 0 s) ≠ (b, Sum.inr k) := by simp [h]
    simp [h', h'']
end PositivityTheory.KReal.Delta
