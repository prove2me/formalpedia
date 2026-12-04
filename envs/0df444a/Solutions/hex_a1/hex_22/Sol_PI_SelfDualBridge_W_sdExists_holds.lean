-- Prove2me | solution 1 for PI.SelfDualBridge.W.sdExists_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:16:29.533915+00:00
-- url     : https://prove2.me/submissions/d775a0e8-4e20-45c1-a166-f528fe57772b

import Mathlib
import Definitions.hex_5e.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SelfDualContinuity_ContinuousReTupSymm
import Definitions.hex_d9.hex_1d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_SdExInst
import Definitions.hex_08.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SelfDualContinuity_SdExistsHolds
import Theorems.hex_aa.hex_c5.Thm_PI_OmFibreUniq_W_SdInst_sdEx_of_psiNT
import Theorems.hex_56.hex_0f.Thm_PI_OmFibreUniq_W_Sd_additive_character_nontrivial
import Theorems.hex_fc.hex_24.Thm_PI_SelfDualBridge_W_sdExists_of_sdEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SelfDualBridge PI.SelfDualBridge.W
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
namespace PI.SelfDualBridge.W
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (ψ : AddChar (AF F) ℂ) (v : HeightOneSpectrum (𝓞 F)) (a : ℕ) (ι : Type) [Fintype ι] :
    PI.SelfDualBridge.SdExists σ J ψ v a ι :=
  sdExists_of_sdEx (PI.OmFibreUniq.W.SdInst.sdEx_of_psiNT PI.OmFibreUniq.W.Sd.additive_character_nontrivial)
    σ J ψ v a ι
end PI.SelfDualBridge.W
