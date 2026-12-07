-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.HeckeMult.one_cl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:06:06.521147+00:00
-- url     : https://prove2.me/submissions/206e0803-7b23-4690-820a-0c0fc22cda28

import Mathlib
import Definitions.hex_db.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUpperLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeMult
variable {R : Type} [CommRing R]
theorem solution {n : ℕ} (i : Fin n) :
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc (Fin.last n) = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
