-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent.log_absNorm_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:17:25.352137+00:00
-- url     : https://prove2.me/submissions/3fe0fdd0-ae4f-4779-a90f-e458a3c572f4

import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_d2.hex_e5.Def_Formalism_DirichletDensity_HostDensityArith
import Definitions.hex_b7.hex_d2.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_AnnihilatorMulRelativeDifferent
import Theorems.hex_ac.hex_f8.Thm_Formalism_MainNotions_DIV_Bridge_LogAbsNormDifferent_log_absNorm_map_gen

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
theorem _root_.solution (D : D7) (τ : D.what₂.Tau) (I : Ideal (𝓞 D.host.E)) :
    Real.log (Ideal.absNorm (I.map (RingOfIntegers.mapRingHom (embTau D τ)))) / (Module.finrank ℚ D.what₂.LL : ℝ) =
      Real.log (Ideal.absNorm I) / (Module.finrank ℚ D.host.E : ℝ) :=
  log_absNorm_map_gen _ I
end Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent
