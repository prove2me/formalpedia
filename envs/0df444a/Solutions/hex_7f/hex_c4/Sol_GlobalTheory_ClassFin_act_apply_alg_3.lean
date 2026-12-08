-- Prove2me | solution 3 for GlobalTheory.ClassFin.act_apply_alg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:25:40.754018+00:00
-- url     : https://prove2.me/submissions/78722c44-9f74-47c9-8c6f-7eccd0c6cdde

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_d0.hex_46.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MatrixKroneckerPowerTensorActionAlgebra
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
open GlobalTheory GlobalTheory.ClassFin
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Type} [CommRing R]
theorem solution {m : ℕ} (d : Fin m → ℕ) (t : TIdx ι d → R) (y : Matrix ι ι R) (k : TIdx ι d) :
    act d t y k = ∑ a : Fin (d k.1) → ι, t ⟨k.1, a⟩ * ∏ j, y (a j) (k.2 j) := by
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
