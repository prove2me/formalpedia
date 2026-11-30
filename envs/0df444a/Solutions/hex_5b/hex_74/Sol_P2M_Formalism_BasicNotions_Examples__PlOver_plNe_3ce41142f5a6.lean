-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__PlOver_plNe_3ce41142f5a6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:52:40.675943+00:00
-- url     : https://prove2.me/submissions/f7887fae-0a3b-4a32-a27a-e24b3f9577fa

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4b.hex_58.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlOver
import Theorems.hex_36.hex_3e.Thm_P2M_Formalism_BasicNotions_Examples__PlOver_exists_over_433e35f3a722

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.PlOver
open NumberField IsDedekindDomain
variable (D : D7)
namespace Formalism.BasicNotions.Examples₂.PlOver
theorem _root_.solution (p : ℕ) [Fact p.Prime] : Nonempty {w : D.what₂.places.Pl // D.what₂.places.resChar w = p} := by
  have := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨P, hP⟩ := Ideal.nonempty_primesOver (S := 𝓞 D.what₂.LL) (Ideal.span {(p : ℤ)})
  exact ⟨(exists_over D p P hP).choose⟩
end Formalism.BasicNotions.Examples₂.PlOver
