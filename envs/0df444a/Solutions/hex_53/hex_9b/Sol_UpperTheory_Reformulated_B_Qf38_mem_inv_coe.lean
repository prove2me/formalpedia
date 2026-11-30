-- Prove2me | solution 1 for UpperTheory.Reformulated.B.Qf38.mem_inv_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:41:11.809165+00:00
-- url     : https://prove2.me/submissions/d4b0d72f-dda1-4432-abfa-64076b0d8a48

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_a0.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ConjEMemHostFIff
import Definitions.hex_d3.hex_78.Def_Formalism_LocalRingCardinality_Params
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_9b.hex_a7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemInvCoe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.Qf38
theorem _root_.solution :
    ∀ (D : Formalism.BasicNotions.D7) {J : Ideal (NumberField.RingOfIntegers D.host.E)},
    J ≠ ⊥ →
      ∀ (x : D.host.E),
        x ∈ (↑J : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers D.host.E)) D.host.E)⁻¹ ↔
          ∀ y ∈ J,
            ∃ (o : NumberField.RingOfIntegers D.host.E),
              (↑o : D.host.E) =
                x *
                  (↑y :
                    D.host.E) := by
  intro D J hJ x
  rw [FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.mpr hJ)]
  constructor
  · intro h y hy
    exact (FractionalIdeal.mem_one_iff _).mp
      (h _ ((FractionalIdeal.mem_coeIdeal _).mpr ⟨y, hy, rfl⟩))
  · intro h z hz
    obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hz
    exact (FractionalIdeal.mem_one_iff _).mpr (h y hy)
end UpperTheory.Reformulated.B.Qf38
