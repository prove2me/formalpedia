-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.Conv.good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:28:17.468129+00:00
-- url     : https://prove2.me/submissions/711cd118-82da-4dea-ab46-1da78f476600

import Mathlib
import Definitions.hex_98.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ContDiffMatrixMul
import Definitions.hex_e8.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_DerivCurveOfHasFDerivAt
import Definitions.hex_5d.hex_90.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_KerInt
import Theorems.hex_34.hex_0a.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_continuous_mR
import Theorems.hex_d6.hex_f3.Thm_PositivityTheory_Rg_Sw_HSt_Conv_kk_contDiffOn
import Theorems.hex_20.hex_e0.Thm_PositivityTheory_Rg_Sw_HSt_Conv_kk_supp
import Theorems.hex_f4.hex_fb.Thm_PositivityTheory_Rg_Sw_HSt_MI_isOpen_Inv
import Theorems.hex_fa.hex_4a.Thm_PositivityTheory_Rg_Sw_HSt_PCD_good_of_joint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.Conv
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.GRH PositivityTheory.Rg.Sw.HSt.MI
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable (m : ℕ) (e : ℤ) (ν : Measure (GR n)) [ν.IsHaarMeasure] (μK : Measure (KR n)) [μK.IsHaarMeasure]
  {β : M2 n → ℝ} (hβ : ContDiff ℝ ∞ β) (hβs : HasCompactSupport β)
include hβ hβs
namespace PositivityTheory.Rg.Sw.HSt.Conv
theorem _root_.solution (h : GR n → ℂ) (hh : Continuous h) :
    PCD.Good (Inv n) (fun x u => h u • kk m e μK β (x, mR u)) :=
  PCD.good_of_joint isOpen_Inv _ (kk_contDiffOn m e μK hβ) (fun u : GR n => mR u) continuous_mR h hh
    (kk_supp m e μK hβs)
end PositivityTheory.Rg.Sw.HSt.Conv
