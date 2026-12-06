-- Prove2me | solution 1 for GlobalTheory.AdelicCoord.pairA_mul_eq_zero_iff_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:24:13.521484+00:00
-- url     : https://prove2.me/submissions/5cbc7338-3d11-4db2-a66d-fd7dc84821c5

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_2c.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLinearCoordinatesContinuousKeepParts
import Theorems.hex_bb.hex_38.Thm_GlobalTheory_SplitHeckeLabel_af_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (incM)
open GlobalTheory.ThetaTransform
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdelicCoord
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.AdelicCoord
theorem _root_.solution (a : AF F) : pairA F 1 0 * a = 0 ↔ fstA F a = 0 := by
  constructor
  · intro h
    have := congrArg (fstA F) h
    rwa [map_mul, map_zero, fstA_pairA, one_mul] at this
  · intro h
    refine af_ext ?_ ?_
    · rw [map_mul, map_zero, fstA_pairA, h, mul_zero]
    · rw [map_mul, map_zero, sndA_pairA, zero_mul]
end GlobalTheory.AdelicCoord
