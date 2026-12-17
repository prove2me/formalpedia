-- Prove2me | solution 1 for GlobalTheory.BcUnique.DensPull.wl_central
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:22:41.352863+00:00
-- url     : https://prove2.me/submissions/d6a4a342-2f16-4c17-a0b7-9037e6856f00

import Mathlib
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Definitions.hex_11.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensMulPullHeadL
import Definitions.hex_ff.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityStandardVolumeFormProduct
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique
open scoped ContDiff Real Topology
open GlobalTheory GlobalTheory.BcUnique GlobalTheory.BcUnique.DensPull
open GlobalTheory.LocFub GlobalTheory.LocFub.TopDens
namespace GlobalTheory.BcUnique.DensPull
theorem _root_.solution (b : Alt (1 + 1)) : b * wl = wl * b :=
  Subalgebra.mem_center_iff.1 (ι_mul_ι_mem_center _ _) b
end GlobalTheory.BcUnique.DensPull
