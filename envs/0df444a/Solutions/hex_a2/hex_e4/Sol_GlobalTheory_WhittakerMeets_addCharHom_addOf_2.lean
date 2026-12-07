-- Prove2me | solution 2 for GlobalTheory.WhittakerMeets.addCharHom_addOf
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T13:21:02.301481+00:00
-- url     : https://prove2.me/submissions/f58984e2-fa87-4b1d-b917-831e7c51b3ad

import Mathlib
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
import Definitions.hex_cd.hex_39.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ExpDefs
import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Definitions.hex_d1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleCharacterGoodIdempotentCuspidalProduc
import Definitions.hex_54.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericMultOneDimOf
import Definitions.hex_1b.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimParabolicInductionCuspidalEqOneStatement
import Definitions.hex_10.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodIdempotentIrreducibleCharacterGenericSumNeZe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.HeightCounting
noncomputable section
open GlobalTheory GlobalTheory.WhittakerMeets
open Formalism.L2.DIV GlobalTheory.FinGL
theorem solution {p r : ℕ} (θ : Multiplicative (ZMod p) →* ℂˣ) (h : unip (ZMod p) r) :
    ((addCharHom (addOf θ) (supHom (ZMod p) r) h : ℂˣ) : ℂ) =
      (θ (Multiplicative.ofAdd (Formalism.L2.NX.supSum r ((h : GL (Fin r) (ZMod p)) : Matrix (Fin r) (Fin r) (ZMod p)))) : ℂ) := by
  exact rfl
