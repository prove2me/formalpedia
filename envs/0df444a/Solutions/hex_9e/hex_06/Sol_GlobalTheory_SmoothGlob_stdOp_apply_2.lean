-- Prove2me | solution 2 for GlobalTheory.SmoothGlob.stdOp_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:58.317258+00:00
-- url     : https://prove2.me/submissions/d7e8e138-4d2c-4ac8-8f96-b80f7f25d8df

import Mathlib
import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedType
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta Matrix Filter
open scoped Topology
open GlobalTheory GlobalTheory.SmoothGlob
variable {n : ℕ}
theorem solution (g : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) : stdOp g v = g *ᵥ v := by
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
  | (try unfold stdOp; first | rfl | simp_all | ring | omega | grind | aesop)
