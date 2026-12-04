-- Prove2me | solution 1 for locJacOrd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:07:04.888252+00:00
-- url     : https://prove2.me/submissions/cce79126-9a23-4129-9645-1581966ce06e

import Mathlib
import Definitions.hex_f5.hex_df.Def_Formalism_PeriodIntegrals_LocJacOrd
import Definitions.hex_8b.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianOrder_LocJacOrdClosed
import Definitions.hex_b7.hex_71.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocJacOrd
import Theorems.hex_41.hex_26.Thm_PI_LocJacOrd_W_locJacOrd_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF F) ℂ)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) :
    PI.LocJacOrd.LocJacOrd (E := E) ψ v :=
  PI.LocJacOrd.W.locJacOrd_closed ψ v
