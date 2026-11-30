-- Prove2me | solution 1 for GlobalTheory.LoopV.Cell.strUp_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:47:24.059397+00:00
-- url     : https://prove2.me/submissions/b433e991-bb1a-46a2-b3cb-246cfebc39a9

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Theorems.hex_fd.hex_1f.Thm_GlobalTheory_LoopV_Cell_strUp_mul
import Theorems.hex_c4.hex_38.Thm_GlobalTheory_LoopV_Cell_up_tri
import Theorems.hex_bb.hex_44.Thm_GlobalTheory_LoopV_Cell_up_det
import Theorems.hex_84.hex_bd.Thm_GlobalTheory_LoopV_Cell_conj_cancel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cell
variable {K : Type} [Field K] {N : ℕ}
namespace GlobalTheory.LoopV.Cell
theorem _root_.solution {U : Matrix (Fin N) (Fin N) K} (h : IsUpUni U) (x : Matrix (Fin N) (Fin N) K) :
    StrUp (U * x * U⁻¹) ↔ StrUp x := by
  have hU := up_tri h
  have hd := up_det h
  have := Matrix.invertibleOfIsUnitDet U hd
  have hUi : U⁻¹.BlockTriangular id := Matrix.blockTriangular_inv_of_blockTriangular hU
  constructor
  · intro hx
    have := strUp_mul hUi hU hx
    rwa [conj_cancel hd] at this
  · intro hx
    exact strUp_mul hU hUi hx
end GlobalTheory.LoopV.Cell
