-- Prove2me | solution 1 for GlobalTheory.T.nonzero_dual_theta_lift_relevant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T03:24:52.878858+00:00
-- url     : https://prove2.me/submissions/185e812b-65f9-41e8-84e6-62223ad93079

import Mathlib
import Definitions.hex_97.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroDualThetaLiftRelevant
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroDualThetaLiftRelevantStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_38.hex_1c.Thm_GlobalTheory_ThKAnisoSmallReG_nonZero_reG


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (V : Spc F E a) (V' : Spc F E a') (W : Spc F E (a + a')), IsTriple B G X om om' →
    IsTriple B (reG G V V' W) X om om' → G.q = 0 → (∃ Φ' ∈ PolData B (reG G V V' W).M', (reG G V V' W).M'.I om' Φ' ≠ 0) →
    ∃ Φ' ∈ PolData B G.M', G.M'.I om' Φ' ≠ 0 := by
  first | exact @GlobalTheory.ThKAnisoSmallReG.nonZero_reG | exact GlobalTheory.ThKAnisoSmallReG.nonZero_reG | (intros; apply GlobalTheory.ThKAnisoSmallReG.nonZero_reG <;> assumption)
end _root_.GlobalTheory.T
