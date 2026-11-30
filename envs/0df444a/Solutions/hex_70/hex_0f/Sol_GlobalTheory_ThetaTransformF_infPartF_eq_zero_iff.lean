-- Prove2me | solution 1 for GlobalTheory.ThetaTransformF.infPartF_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:03:17.310733+00:00
-- url     : https://prove2.me/submissions/b6aa7c97-6714-49ff-ac19-73684a0c403e

import Mathlib
import Definitions.hex_ad.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumF
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_76.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAMulEqZeroIffSnd
import Theorems.hex_79.hex_71.Thm_GlobalTheory_ThetaTransformF_secInf_infPartF
import Theorems.hex_1f.hex_f0.Thm_GlobalTheory_ThetaTransformF_infPartF_smul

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
noncomputable section
open GlobalTheory GlobalTheory.ThetaTransformF
open Formalism.IndefR.DatumF GlobalTheory.ThetaTransform GlobalTheory.SWQ
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E}
namespace GlobalTheory.ThetaTransformF
theorem _root_.solution (z : AF F ⊗[F] E) : infPartF F E z = 0 ↔ pairA F 1 0 • z = 0 := by
  constructor
  · intro h; rw [← secInf_infPartF, h, (secInf F E).map_zero]
  · intro h; rw [← infPartF_smul, h, (infPartF F E).map_zero]
end GlobalTheory.ThetaTransformF
