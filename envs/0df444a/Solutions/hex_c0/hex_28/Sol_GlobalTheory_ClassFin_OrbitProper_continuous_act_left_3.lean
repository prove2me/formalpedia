-- Prove2me | solution 3 for GlobalTheory.ClassFin.OrbitProper.continuous_act_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:28:57.2489+00:00
-- url     : https://prove2.me/submissions/d35c825a-eec7-4841-8c11-ba790c390ddd

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_d5.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TensorSLOrbitMapProperOfIsClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.OrbitProper
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {m : ℕ} (d : Fin m → ℕ)
omit [DecidableEq ι]
theorem solution (y : Matrix ι ι ℂ) : Continuous (fun t : TIdx ι d → ℂ => act d t y) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold TIdx; try unfold act; first | fun_prop | continuity | measurability | simp_all | aesop)
