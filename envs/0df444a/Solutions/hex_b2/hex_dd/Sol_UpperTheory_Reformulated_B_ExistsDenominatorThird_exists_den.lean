-- Prove2me | solution 1 for UpperTheory.Reformulated.B.ExistsDenominatorThird.exists_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:15:53.304045+00:00
-- url     : https://prove2.me/submissions/6b59c6dc-2670-4b09-bc08-8995846eb4a6

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_f4.hex_e4.Def_Formalism_LocalRingCardinality_DataRows
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_ff.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsDenominatorThird

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.ExistsDenominatorThird
theorem _root_.solution :
    ∀ {D : Formalism.BasicNotions.D7} (u : D.what₂.Word) (x : ((D.fm u).lat (0 : ℕ)).V),
    ∃ (d : NumberField.RingOfIntegers D.what₂.LL),
      d ≠ (0 : NumberField.RingOfIntegers D.what₂.LL) ∧
        d • x ∈
          ((D.fm u).lat
              (0 :
                ℕ)).L := by
  intro D u x
  have hx : x ∈ Submodule.span D.what₂.LL
      ((((D.fm u).lat 0).L : Set ((D.fm u).lat 0).V)) := by
    rw [((D.fm u).lat_good 0).2.2]
    exact Submodule.mem_top
  obtain ⟨t, ht⟩ := multiple_mem_span_of_mem_localization_span
    (nonZeroDivisors (NumberField.RingOfIntegers D.what₂.LL)) D.what₂.LL _ x hx
  rw [Submodule.span_eq] at ht
  exact ⟨t.1, nonZeroDivisors.ne_zero t.2, ht⟩
end UpperTheory.Reformulated.B.ExistsDenominatorThird
