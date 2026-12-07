-- Prove2me | solution 1 for GlobalTheory.AnisoMean.decomp_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:21:24.150142+00:00
-- url     : https://prove2.me/submissions/e3644123-ea36-496b-a27f-676a1911f13c

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_15.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittTowerRestrictionUnipotentRadicalInvariantStatement
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertieStatement
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_bb.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AnisotropicTermsMeanZeroUnipotentRadical
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AnisoMean
variable {D : D7}
local infixl:70 " ⬝ " => HMul.hMul
local notation "𝕚⟨" M "⟩" => (Matrix.map M (incA D) : Matrix _ _ (AE D))
namespace GlobalTheory.AnisoMean
theorem _root_.solution {A : Type*} [CommRing A] {w N n' r : ℕ} (T : Matrix (Fin w) (Fin N) A)
    (g : Matrix (Fin N) (Fin N) A) (C C' : Matrix (Fin N) (Fin r) A) (B : Matrix (Fin N) (Fin n') A)
    (P' P : Matrix (Fin r) (Fin N) A) (R : Matrix (Fin n') (Fin N) A)
    (hid : C * P' + (B * R + C' * P) = 1) (hfix : g * C = C) :
    T * g = T + T * (g - 1) * B * R + T * (g - 1) * C' * P := by
  have h0 : (g - 1) * C = 0 := by rw [Matrix.sub_mul, hfix, Matrix.one_mul, sub_self]
  calc T * g = T + T * (g - 1) * (C * P' + (B * R + C' * P)) := by
        rw [hid, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one]
        abel
    _ = T + T * (g - 1) * B * R + T * (g - 1) * C' * P := by
        rw [Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc (T * (g - 1)) C P', Matrix.mul_assoc T (g - 1) C, h0,
          Matrix.mul_zero, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, add_assoc]
end GlobalTheory.AnisoMean
