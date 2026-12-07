-- Prove2me | solution 2 for Formalism.L2.Col.blockZero_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:53:28.572485+00:00
-- url     : https://prove2.me/submissions/0eb5fbce-3a8d-479c-9de9-8e9823d8a8aa

import Mathlib
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_c1.hex_81.Def_Formalism_GL3MeanSquares_RankMulPowThreeHalvesLeFourthPower
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset IsDedekindDomain NumberField
open Formalism Formalism.L2 Formalism.L2.Col
variable {n : ℕ} {κ : Type} [CommRing κ]
variable {K : Type} [Field K]
theorem solution {r : ℕ} (h : r ≤ n) (bl : List ℕ) (M : ↥(blockUT n κ r bl)) :
    (blk0 n κ h bl M : Matrix (Fin r) (Fin r) κ) = restr h (M.1 : Matrix (Fin n) (Fin n) κ) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
