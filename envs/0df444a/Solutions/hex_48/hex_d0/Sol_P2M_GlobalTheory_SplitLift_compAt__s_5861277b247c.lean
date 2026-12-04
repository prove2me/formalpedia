-- Prove2me | solution 1 for P2M_GlobalTheory_SplitLift_compAt__s_5861277b247c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:23:03.857381+00:00
-- url     : https://prove2.me/submissions/784a04f3-d75e-46e7-a4e6-405e00a4e25a

import Mathlib
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Theorems.hex_b5.hex_0d.Thm_GlobalTheory_InertUmax_compAt_tmul
import Theorems.hex_38.hex_20.Thm_GlobalTheory_InertUmax_sgl_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.Aut IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SplitLift
open GlobalTheory.InertUmax
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L
namespace GlobalTheory.SplitLift
theorem _root_.solution (s : SplitPlace L) (a : s.v.adicCompletion L⁺) {w : HeightOneSpectrum (𝓞 L⁺)}
    (hw : w ≠ s.v) : compAt L w (ιs s a) = 0 := by
  rw [ιs, compAt_tmul, sgl_ne L _ _ hw, TensorProduct.tmul_zero]
end GlobalTheory.SplitLift
