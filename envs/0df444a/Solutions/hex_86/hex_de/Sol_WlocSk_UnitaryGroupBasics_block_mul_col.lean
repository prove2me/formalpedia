-- Prove2me | solution 1 for WlocSk.UnitaryGroupBasics.block_mul_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:11:50.827654+00:00
-- url     : https://prove2.me/submissions/669d80b5-1e84-4e5f-a5a5-b1fee079d3e7

import Definitions.hex_30.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ColOfLeftInv
import Definitions.hex_f5.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_MulVecApplyOfRow
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S
noncomputable section
open WlocSk WlocSk.UnitaryGroupBasics
variable {k r : ℕ}
namespace WlocSk.UnitaryGroupBasics
theorem _root_.solution {h g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hh : block k r h) (hg : col k r g) (i q : Fin (2 * r + k + 1)) (hq : q.val ≤ r + k)
    (hi : q.val ≤ i.val ∨ r ≤ i.val) : (h * g) i q = h i q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single q]
  · rw [hg q q hq (by omega), if_pos rfl, mul_one]
  · intro p _ hpq
    by_cases hp : q.val ≤ p.val ∨ r ≤ p.val
    · rw [hg p q hq hp, if_neg hpq, mul_zero]
    · push Not at hp
      have hne : i ≠ p := by
        intro e
        subst e
        omega
      rw [hh.1 i p (by omega), if_neg hne, zero_mul]
  · intro h'
    exact absurd (Finset.mem_univ _) h'
end WlocSk.UnitaryGroupBasics
