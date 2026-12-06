-- Prove2me | solution 1 for GlobalTheory.AdelicCoord.finPart_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:25:01.254687+00:00
-- url     : https://prove2.me/submissions/adec6e9b-d61f-4c79-8aec-78cf523f159b

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_2c.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLinearCoordinatesContinuousKeepParts
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable (D : D7)
namespace GlobalTheory.AdelicCoord
theorem _root_.solution (z : AE D) : finPart D (pairA D.host.F 0 1 • z) = finPart D z := by
  rw [Algebra.smul_def, (finPart D).map_mul]
  have : finPart D (algebraMap (AF D.host.F) (AE D) (pairA D.host.F 0 1)) = 1 := by
    rw [Algebra.TensorProduct.algebraMap_apply]
    show sndA D.host.F (algebraMap (AF D.host.F) (AF D.host.F) (pairA D.host.F 0 1)) ⊗ₜ[D.host.F] (1 : D.host.E) = 1
    rw [Algebra.algebraMap_self, RingHom.id_apply, sndA_pairA]
    rfl
  rw [this, one_mul]
end GlobalTheory.AdelicCoord
