-- Prove2me | solution 3 for BookProof.NavierStokesFlow.SignFlip.flipU_apply_inc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:24:12.504218+00:00
-- url     : https://prove2.me/submissions/bfbfc2f1-fa11-47aa-8ae9-3bb54d9103fe

-- Generated from ChapterNavierStokesSignFlip.lean — theorem BookProof.NavierStokesFlow.SignFlip.flipU_apply_inc
import Mathlib
import Definitions.hex_1d.hex_1e.Def_ChapterNavierStokesSignFlip
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.SignFlip


open scoped ENNReal



open LpNat BookProof.FarisLavine IkebeKato HermiteFarisLavine ShiftHamiltonian AffineFiber

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {D : Submodule ℂ F}
variable {ι : Type*}
theorem solution (p : ι → ℕ) (x : L2I ι) : flipU p x = flipMap p x := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold flipU; try unfold flipMap; first | rfl | omega | ring | norm_num | simp_all | grind)
