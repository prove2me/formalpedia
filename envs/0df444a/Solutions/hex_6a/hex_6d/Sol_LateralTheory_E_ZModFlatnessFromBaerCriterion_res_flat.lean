-- Prove2me | solution 1 for LateralTheory.E.ZModFlatnessFromBaerCriterion.res_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:53:11.984604+00:00
-- url     : https://prove2.me/submissions/5af6fb68-5489-4476-af9b-eeba991d5c02

import Definitions.hex_61.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairHtpyPf
import Definitions.hex_fc.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_TwistTensorRestriction
import Theorems.hex_1a.hex_e7.Thm_LateralTheory_E_ZModFlatnessFromBaerCriterion_flatS_of_sec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ZModFlatnessFromBaerCriterion
namespace LateralTheory.E.ZModFlatnessFromBaerCriterion
theorem _root_.solution (hA : LeafInjSecInj) (hB : LeafInjFlatZMod) (q : ℕ) [NeZero q] (j t : ℤ) :
    FlatS ((res (ZMod q) (tw q j)).X t) := by
  refine flatS_of_sec _ fun U => hB q _ ?_
  have : Injective ((res (ZMod q) (tw q j)).X t) := by
    unfold res; infer_instance
  exact hA q _ U
end LateralTheory.E.ZModFlatnessFromBaerCriterion
