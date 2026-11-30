-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent.log_absNorm_JJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:05:51.279309+00:00
-- url     : https://prove2.me/submissions/e8cce6e5-23d2-4fa5-8fbc-b997abfb937d

import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_d2.hex_e5.Def_Formalism_DirichletDensity_HostDensityArith
import Definitions.hex_b7.hex_d2.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_AnnihilatorMulRelativeDifferent
import Theorems.hex_97.hex_3e.Thm_Formalism_MainNotions_DIV_Bridge_LogAbsNormDifferent_log_absNorm_map
import Theorems.hex_a1.hex_ed.Thm_Formalism_MainNotions_DIV_Bridge_LogAbsNormDifferent_log_absNorm_bbar
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.placeRankTwoOne NumberField Formalism.FrobeniusOrbits
open scoped Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent
namespace Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent
theorem _root_.solution (D : D7) (τ : D.what₂.Tau) :
    2 / (Module.finrank ℚ D.what₂.LL : ℝ) * Real.log (Ideal.absNorm (JJ D τ)) =
      Real.log D.host.rdE - Real.log (D.host.d : ℝ) / 2 := by
  have h := log_absNorm_map D τ (D.host.conj • D.host.𝔟)
  rw [log_absNorm_bbar] at h
  unfold JJ
  have e : 2 / (Module.finrank ℚ D.what₂.LL : ℝ) *
      Real.log (Ideal.absNorm ((D.host.conj • D.host.𝔟).map (RingOfIntegers.mapRingHom (embTau D τ)))) =
      2 * (Real.log (Ideal.absNorm ((D.host.conj • D.host.𝔟).map (RingOfIntegers.mapRingHom (embTau D τ)))) /
        (Module.finrank ℚ D.what₂.LL : ℝ)) := by ring
  rw [e, h]; ring
end Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent
