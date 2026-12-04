-- Prove2me | solution 1 for GlobalTheory.FunObj.funMap_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:04:02.8825+00:00
-- url     : https://prove2.me/submissions/c9bb3c85-0745-43fb-be64-6c48ed5f4b2e

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_07.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCofactorTwistDualWeyl
import Definitions.hex_19.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeylLatticeExistsCofactorTwistDual
import Definitions.hex_a7.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorTwistRelationDualWeightInvolutive
import Definitions.hex_dd.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorTwistRelationRowActEquivariant
import Definitions.hex_27.hex_18.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualIsoDetGenMNeZero
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_69.hex_61.Thm_GlobalTheory_ValCmp_dualIso_map_cofAct
import Theorems.hex_98.hex_da.Thm_GlobalTheory_ValCmp_dualIso_map_genM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker Formalism.GradedWeylDivisibility GlobalTheory.ValCmp
open GlobalTheory GlobalTheory.FunObj
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {n e : ℕ}
namespace GlobalTheory.FunObj
theorem _root_.solution {f g : MP O n} (h : (genM O n).det ^ e * g = cofAct O n f) :
    (genM K n).det ^ e * MvPolynomial.map (algebraMap O K) g = cofAct K n (MvPolynomial.map (algebraMap O K) f) := by
  have h1 := congrArg (MvPolynomial.map (algebraMap O K)) h
  rw [map_mul, map_pow, RingHom.map_det, dualIso_map_genM, dualIso_map_cofAct] at h1
  exact h1
end GlobalTheory.FunObj
