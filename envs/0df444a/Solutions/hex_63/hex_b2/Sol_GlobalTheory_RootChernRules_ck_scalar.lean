-- Prove2me | solution 1 for GlobalTheory.RootChernRules.ck_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:25:32.132638+00:00
-- url     : https://prove2.me/submissions/12122fa6-feb8-4abe-ae86-beedd74f5cd1

import Mathlib
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_41.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedDifference

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV
open GlobalTheory GlobalTheory.RootChernRules
variable {Z : ITh}
namespace GlobalTheory.RootChernRules
theorem _root_.solution {r : ℕ} (P : FPair Z r) (v : ℚ) (h : ∀ i, P.Dv i = v • Z.divP) (k : ℕ) (Q : Z.Ch) :
    ck P k Q = (k : ℚ) * v * Z.capDeg Z.divP ((∑ i, Z.c1 (P.x i) ^ (k - 1)) * Q) := by
  unfold ck
  rw [Finset.sum_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hP := P.hx i
  rw [h, map_smul, Z.cD_divP, smul_zero, sub_zero] at hP
  have hG : Gk Z k (Z.c1 (P.x i)) (Z.c1 (P.x i)) * Q = (k : ℚ) • (Z.c1 (P.x i) ^ (k - 1) * Q) := by
    unfold Gk
    rw [geom_sum₂_self, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_assoc]
  rw [h, hP, hG, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  ring
end GlobalTheory.RootChernRules
