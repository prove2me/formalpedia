-- Prove2me | solution 1 for ColomboGeneralK2.factorial_mul_recursivePf_pullback_eq_sum_tuple
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:45:40.869665+00:00
-- url     : https://prove2.me/submissions/9c6485b6-a232-4807-b15b-d455ec469581

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Definitions.hex_fb.hex_82.Def_ColomboGeneralK2_OddDeBruijnFinite
import Theorems.hex_4d.hex_e9.Thm_ColomboGeneralK2_sum_tupleTerm_eq_factorial_mul_subset_sum
import Theorems.hex_2a.hex_5d.Thm_ColomboGeneralK2_recursivePf_pullback_fin


set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2
theorem _root_.solution
    {R : Type*} [CommRing R] {m s : Nat}
    (Z : Fin s → Fin (2 * m) → Fin 2 → R)
    (w : Fin s → R) :
    (m.factorial : R) *
        recursivePf m (pullbackFinset Z w Finset.univ) =
      ∑ x : Fin m → Fin s,
        (∏ q, w (x q)) *
          (selectedPairMatrix Z (List.Vector.ofFn x)).det := by
  rw [recursivePf_pullback_fin]
  exact (sum_tupleTerm_eq_factorial_mul_subset_sum Z w).symm
end ColomboGeneralK2
