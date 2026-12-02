-- Prove2me | solution 1 for HKOT23.BHH.spectralSupport_mul
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:32:22.484742+00:00
-- url     : https://prove2.me/submissions/c6f6286f-e768-42f5-a1c1-8982ef161b7f

import Definitions.hex_21.hex_7a.Def_HKOT23Verified_HKOT23BHHFrameSupport
import Mathlib
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
theorem solution {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) : HKOT23.BHH.spectralSupport A hA*A=A := by
  classical
  let F := Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (hA.eigenvalues i:ℂ))
  let S := Matrix.diagonal (fun i => if hA.eigenvalues i=0 then (0:ℂ) else 1)
  have hSD : S*D=D := by
    dsimp only [S,D]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : hA.eigenvalues i=0 <;> simp [hi]
  have hspec : A=F D := hA.spectral_theorem
  change F S*A=A
  calc
    _ = F S*F D := congrArg (fun X => F S*X) hspec
    _ = F (S*D) := (F.map_mul' S D).symm
    _ = F D := congrArg F hSD
    _ = _ := hspec.symm
