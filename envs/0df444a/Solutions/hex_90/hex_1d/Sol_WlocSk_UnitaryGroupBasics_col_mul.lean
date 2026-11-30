-- Prove2me | solution 1 for WlocSk.UnitaryGroupBasics.col_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:11:53.685981+00:00
-- url     : https://prove2.me/submissions/a4feb7a1-e48b-4bc5-b1d1-0d06fe1a0f23

import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_d0.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HCReprodM
import Definitions.hex_30.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ColOfLeftInv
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
theorem _root_.solution {g h : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hg : col k r g) (hh : col k r h) : col k r (g * h) := by
  intro i j hj hi
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [hh j j hj (by omega), if_pos rfl, mul_one]
    exact hg i j hj hi
  · intro m _ hmj
    by_cases hm : j.val ≤ m.val ∨ r ≤ m.val
    · rw [hh m j hj hm, if_neg hmj, mul_zero]
    · push Not at hm
      have hne : i ≠ m := by
        intro e
        subst e
        omega
      rw [hg i m (by omega) (by omega), if_neg hne, zero_mul]
  · intro hj'
    exact absurd (Finset.mem_univ j) hj'
end WlocSk.UnitaryGroupBasics
