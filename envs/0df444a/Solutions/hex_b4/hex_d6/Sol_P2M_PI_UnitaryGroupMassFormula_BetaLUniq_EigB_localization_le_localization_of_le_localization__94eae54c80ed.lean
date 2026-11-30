-- Prove2me | solution 1 for P2M_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_localization_le_localization_of_le_localization__94eae54c80ed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:32:54.048755+00:00
-- url     : https://prove2.me/submissions/48b37c47-d7f6-4be2-b91e-37fb0f2dc8ef

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_18.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_EqZeroOfNormLtOne
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
open PI.UnitaryGroupMassFormula.BetaLUniq.EigA
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq PI.UnitaryGroupMassFormula.BetaLUniq.EigB
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {W : Type} [AddCommGroup W] [Module (𝓞 E) W]
namespace PI.UnitaryGroupMassFormula.BetaLUniq.EigB
theorem _root_.solution (p : Ideal (𝓞 E)) [hp : p.IsPrime] {M N : Submodule (𝓞 E) W}
    (h : N ≤ Formalism.HermitianLatticesTheory.localization₂ p M) : Formalism.HermitianLatticesTheory.localization₂ p N ≤ Formalism.HermitianLatticesTheory.localization₂ p M := by
  rintro x ⟨s, hs, hx⟩
  obtain ⟨t, ht, htx⟩ := h hx
  refine ⟨t * s, ?_, by rw [mul_smul]; exact htx⟩
  intro hts
  rcases hp.mem_or_mem hts with h1 | h1
  · exact ht h1
  · exact hs h1
end PI.UnitaryGroupMassFormula.BetaLUniq.EigB
