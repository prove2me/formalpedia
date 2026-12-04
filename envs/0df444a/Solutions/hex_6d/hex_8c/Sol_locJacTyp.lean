-- Prove2me | solution 1 for locJacTyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:07:09.013492+00:00
-- url     : https://prove2.me/submissions/7dc7bfeb-ac42-441d-b6ad-d0dcb4321e73

import Mathlib
import Definitions.hex_c5.hex_db.Def_Formalism_PeriodIntegrals_LocJacTyp
import Definitions.hex_f5.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_LocJacTypClosed
import Definitions.hex_2d.hex_ae.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocJacTyp
import Theorems.hex_83.hex_e0.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_locJacTyp_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF F) ℂ)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) :
    PI.LocJacTyp.LocJacTyp σ ψ v :=
  PI.UnitaryGroupMassFormula.LocJacTyp.locJacTyp_closed σ ψ v
