-- Prove2me | solution 1 for GlobalTheory.WeilContF.finPartF_eInf_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:00:26.987841+00:00
-- url     : https://prove2.me/submissions/7aa7d61e-9a55-4565-b650-5ec993a3d7df

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_f0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftStandardCharacterIndefinite
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.WeilContF
open Formalism.IndefR.DatumF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.WeilContF
theorem _root_.solution (z : AEF F E) : finPartF F E (eInf F • z) = 0 := by
  rw [Algebra.smul_def, map_mul]
  have : finPartF F E (algebraMap (AF F) (AEF F E) (eInf F)) = 0 := by
    show (sndA F (eInf F)) ⊗ₜ[F] (1 : E) = 0
    have : sndA F (eInf F) = 0 := rfl
    rw [this, TensorProduct.zero_tmul]
  rw [this, zero_mul]
end GlobalTheory.WeilContF
