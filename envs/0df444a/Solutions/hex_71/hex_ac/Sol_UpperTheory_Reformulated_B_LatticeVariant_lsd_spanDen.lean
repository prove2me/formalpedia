-- Prove2me | solution 1 for UpperTheory.Reformulated.B.LatticeVariant.lsd_spanDen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:38:43.017243+00:00
-- url     : https://prove2.me/submissions/c7252ea2-3af9-4f73-881f-b4ab077fd00c

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_a0.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ConjEMemHostFIff
import Definitions.hex_d3.hex_78.Def_Formalism_LocalRingCardinality_Params
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_5a.hex_bf.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LatticeVariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.LatticeVariant
theorem _root_.solution :
    ∀ {D : Formalism.BasicNotions.D7} {n : ℕ}
    (L : Submodule (NumberField.RingOfIntegers D.host.E) (Fin n → D.host.E)),
    Submodule.span D.host.E (↑L : Set (Fin n → D.host.E)) = ⊤ →
      ∀ (x : Fin n → D.host.E),
        ∃ (d : NumberField.RingOfIntegers D.host.E),
          d ≠ (0 : NumberField.RingOfIntegers D.host.E) ∧
            (↑d : D.host.E) • x ∈
              L := by
  intro D n L hL x
  have hx : x ∈ Submodule.span D.host.E (↑L : Set (Fin n → D.host.E)) := hL ▸ Submodule.mem_top
  obtain ⟨t, ht⟩ := multiple_mem_span_of_mem_localization_span
    (nonZeroDivisors (NumberField.RingOfIntegers D.host.E)) D.host.E _ x hx
  rw [Submodule.span_eq] at ht
  exact ⟨t.1, nonZeroDivisors.ne_zero t.2, ht⟩
end UpperTheory.Reformulated.B.LatticeVariant
