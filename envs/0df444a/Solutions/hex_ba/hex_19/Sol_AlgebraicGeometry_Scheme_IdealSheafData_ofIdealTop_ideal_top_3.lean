-- Prove2me | solution 3 for AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop_ideal_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:52:13.761049+00:00
-- url     : https://prove2.me/submissions/24280fef-2f49-4a6f-88f5-3d5cf3b0c8e2

import Mathlib
import Definitions.hex_2d.hex_ef.Def_Development_ResolutionOfSingularities_Foundations_Schemes_AffineOpens
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.IdealSheafData
variable {X Y : Scheme.{u}}
theorem solution {Z : Scheme.{u}} [IsAffine Z] (J : Ideal Γ(Z, ⊤)) :
    (ofIdealTop J).ideal ⟨⊤, isAffineOpen_top Z⟩ = J := by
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
  | (try unfold ofIdealTop; try unfold ideal; try unfold isAffineOpen_top; first | rfl | simp_all | ring | omega | grind | aesop)
