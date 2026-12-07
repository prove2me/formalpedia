-- Prove2me | solution 2 for GlobalTheory.ArchSch.darbouxLift_evI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:03:19.731691+00:00
-- url     : https://prove2.me/submissions/83ee34f5-33f9-4f33-8513-bbeb6c06b160

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_aa.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxLiftMulEqZero
import Theorems.hex_cd.hex_20.Thm_GlobalTheory_ArchSch_darbouxLift_fst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch
open GlobalTheory GlobalTheory.ArchSch
namespace GlobalTheory.ArchSch
theorem _root_.solution (F : Type) [Field F] [NumberField F] (ξ : mixedEmbedding.mixedSpace F) :
    evI F (liftA F ξ) = ξ := by
  show InfiniteAdeleRing.ringEquiv_mixedSpace F (liftA F ξ).1 = ξ
  rw [darbouxLift_fst]; exact RingEquiv.apply_symm_apply _ _
end GlobalTheory.ArchSch
