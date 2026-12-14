-- Prove2me | solution 2 for ColomboGeneralK2.groupedSelectedPairMatrix_det_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:44:15.432019+00:00
-- url     : https://prove2.me/submissions/d5f6863e-1e19-47a4-9b3c-4b8f68aa71f3

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 120000
theorem solution {R I : Type*} [CommRing R]
    (Z : I → Fin 2 → Fin 2 → R) (pairs : List.Vector I 1) :
    (groupedSelectedPairMatrix Z pairs).det =
      (selectedPairMatrix Z pairs).det := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
