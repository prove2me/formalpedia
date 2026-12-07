-- Prove2me | solution 2 for Formalism.L2.Col.blkDet_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:51:31.993489+00:00
-- url     : https://prove2.me/submissions/567cbd12-df3d-450a-86f6-c136afebdbf8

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
theorem solution {β : ℕ → ℕ} (c : ℕ) (M : ↥(btG n κ β)) :
    ((blkDet n κ β c M : κˣ) : κ) = ((M.1 : Matrix (Fin n) (Fin n) κ).toSquareBlock (fun i => β i.val) c).det := by 
  rfl
