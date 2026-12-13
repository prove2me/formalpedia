-- Prove2me | solution 2 for ColomboGeneralK2.Odd.splitDet_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:09.377686+00:00
-- url     : https://prove2.me/submissions/58422c56-e07a-49bc-9f27-54cc3f32b768

import Mathlib
import Definitions.hex_9b.hex_c9.Def_ColomboGeneralK2_OddDeBruijnAnalyticTargets
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators
noncomputable section
theorem solution {m : Nat} (r : Nat) (x : Fin (2 * m) → Real)
    (t : Fin m → Real) :
    splitDet r x t t = (groupedSplitMatrix r x t).det := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold splitDet; try unfold groupedSplitMatrix; try unfold det; first | rfl | simp_all | ring | omega | grind | aesop)
