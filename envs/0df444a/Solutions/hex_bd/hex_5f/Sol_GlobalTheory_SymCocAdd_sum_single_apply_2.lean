-- Prove2me | solution 2 for GlobalTheory.SymCocAdd.sum_single_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:44:32.042261+00:00
-- url     : https://prove2.me/submissions/62ccdd6f-740a-4a7a-9fff-5b22ea2fccb0

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_fe.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmCocycleApplyFinsetSumStatement
import Definitions.hex_5b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricCocycleAdditiveEqCoboundaryAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory GlobalTheory.SymCocAdd
variable {R : Type} [CommRing R] {d : ℕ}
theorem solution {M : Type} [AddCommMonoid M] (s : Finset (Fin d)) (w : Fin d → M) (i : Fin d) :
    (∑ j ∈ s, Pi.single j (w j) : Fin d → M) i = if i ∈ s then w i else 0 := by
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
