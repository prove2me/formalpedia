-- Prove2me | solution 1 for Formalism.L2.Host.PiBar.overP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:42:42.792478+00:00
-- url     : https://prove2.me/submissions/40856844-1b8b-4607-9816-17d95e8dc56e

import Definitions.hex_64.hex_85.Def_Formalism_LocalToGlobal_UnitaryNorms_CharHost
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {R : Ranks} {H : Formalism.BasicNotions.Host R}
namespace Formalism.L2.Host
namespace PiBar
theorem _root_.solution (P : PiBar H) {k : Fin 2} {w : HeightOneSpectrum (𝓞 H.E)} (hw : P.Div k w) : OverP H (H.g k) w := by
  have h := P.pb_over k
  rw [← hw] at h
  have h2 : algebraMap (𝓞 H.K) (𝓞 H.E) ((H.g k : ℕ) : 𝓞 H.K) ∈ w.asIdeal := h
  rwa [map_natCast] at h2
end PiBar
end Formalism.L2.Host
