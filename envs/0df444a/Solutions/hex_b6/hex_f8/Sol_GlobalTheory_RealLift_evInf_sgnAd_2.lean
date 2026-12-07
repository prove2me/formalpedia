-- Prove2me | solution 2 for GlobalTheory.RealLift.evInf_sgnAd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:52:59.015366+00:00
-- url     : https://prove2.me/submissions/8699e71c-14c0-4a8c-a96c-d4e4a8602109

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtAlgebraMapSgnAdSubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.RealLift
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU Classical
variable {F : Type} [Field F] [NumberField F]
theorem solution (w v : InfinitePlace F) : evInf F v (sgnAd w) = if v = w then -1 else 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
