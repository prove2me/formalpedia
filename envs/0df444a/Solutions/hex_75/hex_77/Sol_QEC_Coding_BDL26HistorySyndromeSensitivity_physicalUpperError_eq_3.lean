-- Prove2me | solution 3 for QEC.Coding.BDL26HistorySyndromeSensitivity.physicalUpperError_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:58:48.975793+00:00
-- url     : https://prove2.me/submissions/ec55ca31-eb3b-4905-abc4-05d31ef496af

import Definitions.hex_30.hex_0f.Def_QEC_Coding_FiniteAlternatingConstruction_HistorySyndromeSensitivity_Snapshots
import Definitions.hex_51.hex_a7.Def_QEC_Coding_FiniteAlternatingConstruction_RXErrorPullback
import Definitions.hex_ed.hex_95.Def_QEC_Coding_FiniteAlternatingConstruction_RZErrorPullback
import Definitions.hex_47.hex_0d.Def_QEC_Coding_FiniteAlternatingConstruction_HistorySyndromeSensitivity_Preimages
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26HistorySyndromeSensitivity
open BDL26FiniteTannerSquare BDL26IndexedDecoder BDL26OwnerIncidenceMasks
open MultiscaleDecoder
open scoped Classical
variable (S : OddScale) (n : Nat)
theorem solution (i : StepIndex n)
    (e : (SuffixData S n).family.Cochain1 i.succ) :
    physicalUpperError S n i e = e := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold physicalUpperError; first | rfl | ring | abel | norm_num | simp_all | grind)
