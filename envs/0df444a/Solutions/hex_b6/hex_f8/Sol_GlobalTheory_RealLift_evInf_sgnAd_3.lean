-- Prove2me | solution 3 for GlobalTheory.RealLift.evInf_sgnAd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:45:12.625573+00:00
-- url     : https://prove2.me/submissions/7e2d5f42-2a09-4f25-8993-3c40112e413c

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold evInf; try unfold sgnAd; first | rfl | ring | abel | norm_num | simp_all | grind)
