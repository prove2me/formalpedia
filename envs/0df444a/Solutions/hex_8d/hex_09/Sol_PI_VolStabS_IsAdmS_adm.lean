-- Prove2me | solution 1 for PI.VolStabS.IsAdmS.adm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T10:59:18.297954+00:00
-- url     : https://prove2.me/submissions/d90df9a0-09a4-480b-8969-b2757ced035e

import Mathlib
import Definitions.hex_f1.hex_52.Def_Formalism_PeriodIntegrals_VolFromSW
import Definitions.hex_4c.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_SiegelWeilNarrowOfWide
import Definitions.hex_7a.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_VolStabFromSWS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
open scoped TensorProduct
open Formalism.L2.SG.Pf.NcWeil (StabilizerFirstChernCompatibility IsSmoothCc)
namespace PI.VolStabS
namespace IsAdmS
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {M a : ℕ}
    {Φ : (Fin a → Fin M → AF F ⊗[F] E) → ℂ} (h : IsAdmS F E Φ) : IsAdm F E Φ := by
  obtain ⟨d, b, Φinf, Φf, Φv, h1, h2, h3, h4, -⟩ := h
  exact ⟨d, b, Φinf, Φf, Φv, h1, h2, h3, h4⟩
end IsAdmS
end PI.VolStabS
