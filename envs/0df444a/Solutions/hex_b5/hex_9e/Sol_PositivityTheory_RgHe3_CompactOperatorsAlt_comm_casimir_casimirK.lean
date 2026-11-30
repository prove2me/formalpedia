-- Prove2me | solution 1 for PositivityTheory.RgHe3.CompactOperatorsAlt.comm_casimir_casimirK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:01:18.756285+00:00
-- url     : https://prove2.me/submissions/182e8644-2d14-48b7-9b73-dcaadcecdd75

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Definitions.hex_4d.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_CasimirCommutation_CommCasimirCasimirK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Module.End
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open PositivityTheory.RgHe3.CompactOperatorsAlt
variable {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
namespace PositivityTheory.RgHe3.CompactOperatorsAlt
theorem _root_.solution {E : Fin n → Fin n → Module.End ℂ M} (hE : IsGlRep E) (ε : Fin n → Bool) :
    Commute (casimirK ε E) (casimir E) := by
  have hc : ∀ c d, Commute (E c d) (casimir E) := by
    intro c d
    have key : ∀ a b, E c d * (E a b * E b a) - E a b * E b a * E c d =
        ((if d = a then E c b else 0) - (if b = c then E a d else 0)) * E b a +
          E a b * ((if d = b then E c a else 0) - (if a = c then E b d else 0)) := by
      intro a b
      rw [← hE c d a b, ← hE c d b a]
      noncomm_ring
    show E c d * casimir E = casimir E * E c d
    rw [← sub_eq_zero, casimir, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, key]
    simp [sub_mul, mul_sub, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul,
      mul_ite]
  exact Commute.sum_left _ _ _ fun a _ => Commute.sum_left _ _ _ fun b _ => (hc a b).mul_left (hc b a)
end PositivityTheory.RgHe3.CompactOperatorsAlt
