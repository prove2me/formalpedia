-- Prove2me | solution 1 for GlobalTheory.LKMid.tensorMap_padicUnramifiedFrobenius_iterate_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:59:47.06315+00:00
-- url     : https://prove2.me/submissions/5f0adfa6-d3a0-4c9e-a05b-62ee34aa94d7

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_08.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearFixedSpan
import Definitions.hex_87.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobQFixedMemRange
import Definitions.hex_1f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Hilbert90TensorPadicUnramifiedExtension
import Theorems.hex_6c.hex_6d.Thm_GlobalTheory_LKMid_padicUnramifiedFrobenius_iterate_degree_apply_eq
import Theorems.hex_94.hex_7b.Thm_GlobalTheory_LKMid_tensorMap_padicUnramifiedFrobenius_iterate_tmul
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKMid
variable (p : ℕ) [Fact p.Prime]
variable (B : Type) [CommRing B] [Algebra ℚ_[p] B]
namespace GlobalTheory.LKMid
theorem _root_.solution (r : ℕ) (hr : 0 < r) (x : B ⊗[ℚ_[p]] Qr p r) :
    (⇑(Algebra.TensorProduct.map (AlgHom.id ℚ_[p] B) (frobQ p r)))^[r] x = x := by
  change ((Algebra.TensorProduct.map (AlgHom.id ℚ_[p] B) (frobQ p r)).toRingHom ^ r) x = x
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul b y =>
    rw [RingHom.coe_pow]
    exact (tensorMap_padicUnramifiedFrobenius_iterate_tmul p B r r b y).trans (by rw [padicUnramifiedFrobenius_iterate_degree_apply_eq p r hr])
  | add x y hx hy => rw [map_add, hx, hy]
end GlobalTheory.LKMid
