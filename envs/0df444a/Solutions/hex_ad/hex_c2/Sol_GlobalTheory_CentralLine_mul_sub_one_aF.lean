-- Prove2me | solution 1 for GlobalTheory.CentralLine.mul_sub_one_aF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:06:01.100268+00:00
-- url     : https://prove2.me/submissions/2d825f98-b619-4cff-a0f5-952428820d63

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_17.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DblCol
import Definitions.hex_f2.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCentralCircleOneParameterUnitaryRealPlace
import Theorems.hex_4f.hex_38.Thm_GlobalTheory_CentralLine_mk_sub
import Theorems.hex_4f.hex_f6.Thm_GlobalTheory_CentralLine_mk_one
import Theorems.hex_d0.hex_99.Thm_GlobalTheory_CentralLine_mk_zero
import Theorems.hex_26.hex_3f.Thm_GlobalTheory_CentralLine_mul_mk_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.RealLift.Dbl
noncomputable section
open GlobalTheory GlobalTheory.CentralLine
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.CentralLine
theorem _root_.solution (i₀ : {w : InfinitePlace F // w.IsReal}) (t : ℝ) (u : AF F) (hu : evI F u = 0) :
    u * (aF F i₀ t - 1) = 0 := by
  have : aF F i₀ t - 1 = mk F ((Function.update (1 : {w : InfinitePlace F // w.IsReal} → ℝ) i₀ (Real.cos t), 1) - 1 : mixedEmbedding.mixedSpace F) 0 := by
    rw [aF, ← mk_one (F := F), mk_sub, sub_self]
  rw [this, mul_mk_zero, show InfiniteAdeleRing.ringEquiv_mixedSpace F u.1 = 0 from hu, zero_mul, mk_zero]
end GlobalTheory.CentralLine
