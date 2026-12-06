-- Prove2me | solution 1 for GlobalTheory.BKReal.glue_const
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-05T20:59:11.01181+00:00
-- url     : https://prove2.me/submissions/cf48f7a0-63b6-422a-9249-9ebe5eff21d1

import Mathlib
import Definitions.hex_dd.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesVecReduceModUMulVec
import Definitions.hex_fc.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsUltrametricDistFinExt
import Definitions.hex_e6.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAdicCompleteOfPowLe
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_be.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsGenIsUnitSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKReal
variable {O B R : Type} [CommRing O] [CommRing B] [CommRing R] [Algebra O B] [Algebra O R]
  {a : ℕ} [NeZero a] (c : (ZMod a → O) →ₐ[O] R) (f : B →ₐ[O] R)
theorem solution (b : B) : glue c f (fun _ => b) = f b := by
  simp only [glue_apply]
  rw [← Finset.sum_mul, sum_idem, one_mul]
