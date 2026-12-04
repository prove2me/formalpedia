-- Prove2me | solution 1 for Formalism.L2.Col.til_tmv_padM_cc
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T13:17:56.17115+00:00
-- url     : https://prove2.me/submissions/c6c5701a-37e6-495e-be66-d544c0bba673

import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Definitions.hex_40.hex_e8.Def_Formalism_LocalToGlobal_Columns_TiedTilA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
variable {R : Type} [CommRing R] {n : ℕ}
theorem solution (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) : padM R n A i.castSucc j.castSucc = A i j := by
  simp [padM]
