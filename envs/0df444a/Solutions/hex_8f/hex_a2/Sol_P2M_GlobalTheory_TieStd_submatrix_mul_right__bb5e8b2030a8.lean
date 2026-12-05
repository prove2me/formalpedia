-- Prove2me | solution 1 for P2M_GlobalTheory_TieStd_submatrix_mul_right__bb5e8b2030a8
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:49:34.664713+00:00
-- url     : https://prove2.me/submissions/d7d4b829-b92e-4e6e-895e-a3f799f8751a

import Mathlib
import Definitions.hex_fe.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsConstAlongSingleton_e9345436ce1f836b
import Definitions.hex_8b.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTSubmatrixMul
import Definitions.hex_d6.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviSubgroupLeGradedIsotropicFlagLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open scoped TensorProduct
open GlobalTheory GlobalTheory.TieStd
theorem solution {R : Type} [CommRing R] {m n o p : ℕ} (P : Matrix (Fin m) (Fin n) R)
    (Q : Matrix (Fin n) (Fin o) R) (e : Fin p → Fin o) : (P * Q).submatrix id e = P * Q.submatrix id e := by
  ext i j; simp [Matrix.mul_apply]
