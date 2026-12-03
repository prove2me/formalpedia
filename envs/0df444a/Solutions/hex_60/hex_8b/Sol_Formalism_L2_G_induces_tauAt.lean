-- Prove2me | solution 1 for Formalism.L2.G.induces_tauAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:07:33.946728+00:00
-- url     : https://prove2.me/submissions/3ed29a7d-19fb-4949-8c3a-45afa4e547ba

import Definitions.hex_64.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_CharZeroWittQuadratic
import Definitions.hex_b2.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ExtWEx
import Theorems.hex_2d.hex_07.Thm_Formalism_L2_G_placeOf_tauAt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a0.hex_1c.Thm_Formalism_L2_G_induces


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.G IsLocalRing IntermediateField NumberField IsDedekindDomain
variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {LL : Type} [Field LL] [NumberField LL]
namespace Formalism.L2.G
theorem _root_.solution (w : HeightOneSpectrum (𝓞 LL)) (hw : (p : 𝓞 LL) ∈ w.asIdeal) (x : LL) :
    w.valuation LL x ≤ 1 ↔
      embL (tauAt p n w hw) x ∈ Set.range (algebraMap (Ot (tauAt p n w hw)) (Lt (tauAt p n w hw))) := by
  have := induces (τ := tauAt p n w hw) x
  rwa [placeOf_tauAt] at this
end Formalism.L2.G
