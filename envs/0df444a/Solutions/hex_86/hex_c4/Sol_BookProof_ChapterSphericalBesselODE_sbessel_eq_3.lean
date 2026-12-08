-- Prove2me | solution 3 for BookProof.ChapterSphericalBesselODE.sbessel_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:23:17.787797+00:00
-- url     : https://prove2.me/submissions/ecfd3e1d-510a-4c95-b475-a4bbcebb8853

-- Generated from ChapterSphericalBesselODE.lean — theorem BookProof.ChapterSphericalBesselODE.sbessel_eq
import Mathlib
import Definitions.hex_98.hex_b9.Def_ChapterSphericalBesselODE
import Definitions.hex_94.hex_4b.Def_ChapterSphericalBessel
open BookProof.ChapterSphericalBessel
open BookProof.ChapterSphericalBesselODE



open BookProof.ChapterSphericalBessel
theorem solution (l : ℕ) (r : ℝ) : sbessel l r = r ^ l * gIter l r := by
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
  | (try unfold sbessel; try unfold gIter; first | rfl | omega | ring | norm_num | simp_all | grind)
