-- Prove2me | solution 3 for Formalism.CoboundaryTransfers.WachMod.d1_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:31:31.654595+00:00
-- url     : https://prove2.me/submissions/d07a53d7-fbbb-45bf-a927-35327051800c

import Definitions.hex_93.hex_c6.Def_Formalism_CoboundaryTransfers_StatementAPI
import Definitions.hex_86.hex_5f.Def_Formalism_CoboundaryTransfers_GammaStableTransfers_MemCoboundariesOfIsOneCoboundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.CoboundaryTransfers
open Formalism.CoboundaryTransfers.WachMod
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {B : Base O A} {M : ℕ}
  {D : Type} [AddCommGroup D] [Module A D] [Module O D] [IsScalarTower O A D]
  (W : WachMod B M D)
theorem solution (y z : D) : W.d1 y z = (W.γ y - y) - (W.φ z - z) := by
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
  | (try unfold W.d1; first | rfl | simp_all | ring | omega | grind | aesop)
