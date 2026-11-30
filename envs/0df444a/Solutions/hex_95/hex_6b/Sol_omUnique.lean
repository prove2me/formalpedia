-- Prove2me | solution 1 for omUnique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:40:36.279902+00:00
-- url     : https://prove2.me/submissions/10a1e0d2-5f7d-461a-9024-4ad74ece4365

import Mathlib
import Definitions.hex_bb.hex_37.Def_Formalism_PeriodIntegrals_OmFibreUniq
import Definitions.hex_c6.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_GramMapFibreUniqueness
import Definitions.hex_2e.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_AdditiveCharacterNontrivial
import Definitions.hex_d9.hex_1d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_SdExInst
import Definitions.hex_1a.hex_3e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OmFibreUniq
import Theorems.hex_aa.hex_c5.Thm_PI_OmFibreUniq_W_SdInst_sdEx_of_psiNT
import Theorems.hex_56.hex_0f.Thm_PI_OmFibreUniq_W_Sd_additive_character_nontrivial
import Theorems.hex_1a.hex_fe.Thm_PI_OmFibreUniq_W_omUnique_of_sdEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF F) ℂ)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (a : ℕ) :
    PI.OmFibreUniq.OmUnique σ J ψ v a :=
  PI.OmFibreUniq.W.omUnique_of_sdEx
    (PI.OmFibreUniq.W.SdInst.sdEx_of_psiNT PI.OmFibreUniq.W.Sd.additive_character_nontrivial) σ J ψ v a
