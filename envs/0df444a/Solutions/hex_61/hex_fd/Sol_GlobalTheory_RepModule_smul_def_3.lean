-- Prove2me | solution 3 for GlobalTheory.RepModule.smul_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:31:33.213065+00:00
-- url     : https://prove2.me/submissions/18b67a55-1368-4685-b726-8e6f8bff9474

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
import Definitions.hex_5e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepBasisCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.RepModule
variable {R Λ n : Type} [CommRing R] [Ring Λ] [Algebra R Λ] [Fintype n] [DecidableEq n]
  (ρ : Λ →ₐ[R] Matrix n n R)
theorem solution (a : Λ) (v : Rep ρ) : a • v = (ρ a *ᵥ (v : n → R) : n → R) := by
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
