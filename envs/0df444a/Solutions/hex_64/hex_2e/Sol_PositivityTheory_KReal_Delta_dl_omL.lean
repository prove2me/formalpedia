-- Prove2me | solution 1 for PositivityTheory.KReal.Delta.dl_omL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:43:47.45963+00:00
-- url     : https://prove2.me/submissions/444b36a8-5858-4e7a-8b2f-03a84a17d266

import Definitions.hex_d0.hex_af.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDefs
import Definitions.hex_99.hex_52.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDelta
import Theorems.hex_ec.hex_c8.Thm_PositivityTheory_KReal_Delta_dl_lowL
import Theorems.hex_1d.hex_82.Thm_PositivityTheory_KReal_Delta_dl_raiL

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
theorem _root_.solution (a b : Ix p q) (k : Fin r) (f : Pol p q r s) :
    dl p q r s (omE (a, Sum.inl k) (b, Sum.inl k) f) =
      (omE ((a, Sum.inl k) : Ln p q r 0) (b, Sum.inl k)).rTensor _ (dl p q r s f) := by
  simp only [omE, LinearMap.add_apply, Module.End.mul_apply, map_add, dl_raiL, dl_lowL,
    LinearMap.rTensor_add, LinearMap.rTensor_mul]
  by_cases h : a = b
  · subst h
    simp [LinearMap.rTensor_smul, Module.End.one_eq_id, LinearMap.rTensor_id]
  · have h' : ((a, Sum.inl k) : Ln p q r s) ≠ (b, Sum.inl k) := by simp [h]
    have h'' : ((a, Sum.inl k) : Ln p q r 0) ≠ (b, Sum.inl k) := by simp [h]
    simp [h', h'']
end PositivityTheory.KReal.Delta
