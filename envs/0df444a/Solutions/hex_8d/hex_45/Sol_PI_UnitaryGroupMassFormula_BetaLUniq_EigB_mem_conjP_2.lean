-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.BetaLUniq.EigB.mem_conjP
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:58:39.676381+00:00
-- url     : https://prove2.me/submissions/e76613c8-aaa7-4336-9e8a-6e8d6a1af44f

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
theorem solution (P : HeightOneSpectrum (𝓞 E)) (s : 𝓞 E) : s ∈ (conjPrime₂ P).asIdeal ↔ cO s ∈ P.asIdeal := by 
  exact Iff.rfl
