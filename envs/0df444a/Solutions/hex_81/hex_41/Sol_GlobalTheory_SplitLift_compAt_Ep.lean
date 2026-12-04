-- Prove2me | solution 1 for GlobalTheory.SplitLift.compAt_Ep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:39:32.609529+00:00
-- url     : https://prove2.me/submissions/63e20311-5b97-4368-b024-578b06504881

import Mathlib
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Theorems.hex_48.hex_d0.Thm_P2M_GlobalTheory_SplitLift_compAt__s_5861277b247c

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
theorem _root_.solution (s : SplitPlace L) (δ : L) {w : HeightOneSpectrum (𝓞 L⁺)} (hw : w ≠ s.v) :
    compAt L w (Ep s δ) = 0 := by
  rw [Ep, map_add, map_mul, compAt_ιs s _ hw, compAt_ιs s _ hw]; ring
end GlobalTheory.SplitLift
