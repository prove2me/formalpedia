-- Prove2me | solution 1 for WlocSk.UnitaryGroupBasics.mul_apply_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:20:37.033976+00:00
-- url     : https://prove2.me/submissions/86d5fa97-b1be-47d9-a76b-71ae86c65f22

import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_d0.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HCReprodM
import Definitions.hex_30.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ColOfLeftInv
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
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
    (hg : col k r g) (hh : col k r h) (i j : Fin (2 * r + k + 1)) (hir : i.val < r)
    (hj : j.val ≤ r + k) (hij : i.val < j.val) (hji : j.val ≤ i.val + 1 ∨ r ≤ i.val + 1) :
    (g * h) i j = g i j + h i j := by
  have term : ∀ m : Fin (2 * r + k + 1),
      g i m * h m j = (if m = i then h i j else 0) + (if m = j then g i j else 0) := by
    intro m
    by_cases hmi : m.val ≤ i.val
    · rw [hg i m (by omega) (Or.inl hmi)]
      have hmj : m ≠ j := by
        intro e
        subst e
        omega
      rw [if_neg hmj, add_zero]
      by_cases e : m = i
      · subst e
        rw [if_pos rfl, if_pos rfl, one_mul]
      · rw [if_neg (Ne.symm e), if_neg e, zero_mul]
    · rw [hh m j hj (by omega)]
      have hm : m ≠ i := by
        intro e
        subst e
        omega
      rw [if_neg hm, zero_add]
      by_cases e : m = j
      · subst e
        rw [if_pos rfl, if_pos rfl, mul_one]
      · rw [if_neg e, if_neg e, mul_zero]
  rw [Matrix.mul_apply, Finset.sum_congr rfl (fun m _ => term m), Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _),
    add_comm]
end WlocSk.UnitaryGroupBasics
