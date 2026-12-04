-- Prove2me | solution 1 for GlobalTheory.Hk3.MinuscTopLocal.unif_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:12:24.045573+00:00
-- url     : https://prove2.me/submissions/afd20041-12e9-4e16-924a-a9d2dad405ae

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_c8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementaryDivisorsMulMinusculeTopTerm
import Definitions.hex_0e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CartanExponentsNonnegMinusculeTopProduct
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField Matrix
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.MinuscTopLocal
namespace GlobalTheory.Hk3.MinuscTopLocal
theorem _root_.solution {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {ϖ : v.adicCompletion F} (hϖ : Formalism.UG.IsUnifV F v ϖ) : ϖ ≠ 0 := by
  intro h
  rw [Formalism.UG.IsUnifV, h, map_zero] at hϖ
  exact WithZero.zero_ne_coe hϖ
end GlobalTheory.Hk3.MinuscTopLocal
