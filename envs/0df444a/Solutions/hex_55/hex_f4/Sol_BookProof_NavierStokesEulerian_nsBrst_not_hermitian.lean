-- Prove2me | solution 1 for BookProof.NavierStokesEulerian.nsBrst_not_hermitian
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T23:23:32.611545+00:00
-- url     : https://prove2.me/submissions/c3d4d847-217f-466b-a940-0e1075b4813e

-- Generated from ChapterNavierStokesEulerian.lean — solution of BookProof.NavierStokesEulerian.nsBrst_not_hermitian
import Mathlib
import Definitions.hex_ba.hex_6e.Def_ChapterNavierStokesEulerian
import Theorems.hex_d9.hex_c1.Thm_BookProof_NavierStokesFlow_nsBrst_adjoint
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_c4.hex_8b.Def_ChapterGhostField
import Definitions.hex_dd.hex_bd.Def_ChapterNavierStokesFlow
open BookProof.NavierStokesEulerian




open BookProof.NavierStokesFlow Matrix
open BookProof.NavierStokesFlow

set_option maxHeartbeats 1000000 in
theorem solution {n : ℕ} (d : NSTruncation n) (h : nsDivergence d ≠ 0) :
    (nsBrstCharge d)ᴴ ≠ nsBrstCharge d := by

  intro hEq
  apply h
  ext a b
  have := congrFun (congrFun hEq (a, 0)) (b, 1)
  rw [nsBrst_adjoint] at this
  simpa [nsBrstCharge, Matrix.kroneckerMap_apply, BookProof.GhostField.psi,
    BookProof.GhostField.psiDag] using this.symm
