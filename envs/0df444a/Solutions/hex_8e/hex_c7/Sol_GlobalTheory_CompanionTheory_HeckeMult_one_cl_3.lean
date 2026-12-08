-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.HeckeMult.one_cl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:46:54.533776+00:00
-- url     : https://prove2.me/submissions/e46bac3d-4d87-427b-96f9-74c77082b2bf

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
  | (try unfold i.castSucc; try unfold Fin.last; first | rfl | simp_all | ring | omega | grind | aesop)
