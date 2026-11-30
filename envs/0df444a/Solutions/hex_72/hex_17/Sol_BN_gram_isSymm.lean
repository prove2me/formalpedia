-- Prove2me | solution 1 for BN.gram_isSymm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:09:11.204175+00:00
-- url     : https://prove2.me/submissions/f4e8e481-62aa-4779-8b54-095a67f34a62

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane

set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution (z : n → Fin 2 → ℝ) : (gram z).IsSymm :=
  IsSymm.ext fun i j => dotProduct_comm (z j) (z i)
end BN
