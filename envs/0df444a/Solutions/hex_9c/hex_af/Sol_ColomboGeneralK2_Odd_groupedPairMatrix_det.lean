-- Prove2me | solution 1 for ColomboGeneralK2.Odd.groupedPairMatrix_det
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:32:06.301715+00:00
-- url     : https://prove2.me/submissions/75dc0858-b15b-4124-aaed-da7961c22082

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
import Theorems.hex_5f.hex_19.Thm_ColomboGeneralK2_Odd_groupedPairMatrix_eq_groupedSelectedPairMatrix
import Theorems.hex_e6.hex_71.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_det

set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section
namespace ColomboGeneralK2
namespace Odd
theorem _root_.solution {R I : Type*} [CommRing R] {m : Nat}
    (Z : I → Fin (2 * m) → Fin 2 → R) (t : Fin m → I) :
    (Odd.groupedPairMatrix Z t).det =
      (-1 : R) ^ (m.choose 2) *
        (selectedPairMatrix Z (List.Vector.ofFn t)).det := by
  rw [Odd.groupedPairMatrix_eq_groupedSelectedPairMatrix]
  exact groupedSelectedPairMatrix_det Z (List.Vector.ofFn t)
end Odd
end ColomboGeneralK2
