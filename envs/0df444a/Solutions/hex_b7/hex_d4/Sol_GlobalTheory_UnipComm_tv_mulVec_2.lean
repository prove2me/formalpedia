-- Prove2me | solution 2 for GlobalTheory.UnipComm.tv_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:42:42.64695+00:00
-- url     : https://prove2.me/submissions/05b114fb-79ac-4e82-b91d-dbb77e1ac635

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_38.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipLeStabP
import Definitions.hex_7a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairOfPair
import Definitions.hex_4c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTorusHyperbolicPairStatement
import Definitions.hex_76.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterMultiplicativeStabilizer
import Theorems.hex_70.hex_d9.Thm_GlobalTheory_LeviTorusExists_vecMulVec_mulVec_eq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnipComm
open Matrix GlobalTheory.LeviTorusExists
variable {R : Type} [CommRing R] {d d₁ : ℕ} {c : R →+* R} {j : Matrix (Fin d) (Fin d) R}
namespace GlobalTheory.UnipComm
theorem _root_.solution (x : Fin d → R) (b : R) (v : Fin d → R) :
    tv c j x b *ᵥ v = v + (-(sesq c j v x * b)) • x := by
  rw [tv, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec_eq, smul_smul, sub_eq_add_neg, neg_smul, sesq, mul_comm]
end GlobalTheory.UnipComm
