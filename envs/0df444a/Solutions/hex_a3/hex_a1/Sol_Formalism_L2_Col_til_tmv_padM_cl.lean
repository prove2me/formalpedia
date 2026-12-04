-- Prove2me | solution 1 for Formalism.L2.Col.til_tmv_padM_cl
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T13:18:27.940936+00:00
-- url     : https://prove2.me/submissions/d0104c8e-eab1-4d80-9478-43d9f7c244f6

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
theorem solution (A : Matrix (Fin n) (Fin n) R) (i : Fin n) : padM R n A i.castSucc (Fin.last n) = 0 := by
  simp [padM]
