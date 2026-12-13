-- Prove2me | solution 2 for DistanceGeometry.centeredGram_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:59:23.004799+00:00
-- url     : https://prove2.me/submissions/99278a91-55e5-41d4-a88e-c204aae7eb66

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Definitions.hex_5b.hex_7e.Def_LeanPool_DistanceGeometry_Defs
set_option autoImplicit true
@[expose] public section
public section
open DistanceGeometry
open scoped RealInnerProductSpace
variable {n k : ℕ}
theorem solution [NeZero n] (D : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    centeredGram D i j = (D 0 i + D 0 j - D i j) / 2 := by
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
  | (try unfold centeredGram; first | rfl | simp_all | ring | omega | grind | aesop)
