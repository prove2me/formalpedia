-- Prove2me | solution 3 for PositivityTheory.RgUd.Prod.CS.sc_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:22:45.92152+00:00
-- url     : https://prove2.me/submissions/42145a96-06c3-4dd2-838a-ae1c2ae61287

import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_90.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_CentralGenerators_CentralSubGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.CS
variable {k : Type} [Field k]
theorem solution (n : ℕ) : sc n (1 : kˣ) = 1 := by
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
