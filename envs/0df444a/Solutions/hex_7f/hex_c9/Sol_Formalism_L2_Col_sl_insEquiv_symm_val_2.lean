-- Prove2me | solution 2 for Formalism.L2.Col.sl_insEquiv_symm_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:56:25.010285+00:00
-- url     : https://prove2.me/submissions/21979873-c5e5-4047-9dd8-f59d20388d80

import Mathlib
import Definitions.hex_d0.hex_25.Def_Formalism_LocalToGlobal_Columns_OcbLevIsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {κ : Type} [CommRing κ]
theorem solution {N c k N' : ℕ} (hk : k ≤ N) (hN : N' = N + c) (p : Fin N) :
    ((insEquiv N c k N' hk hN).symm (Sum.inl p)).val = if p.val < k then p.val else p.val + c := by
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
  | (try unfold insEquiv; try unfold symm; try unfold Sum.inl; first | rfl | simp_all | ring | omega | grind | aesop)
