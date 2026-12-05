-- Prove2me | solution 1 for PositivityTheory.RL.Fock.iota_hop
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:43:21.703632+00:00
-- url     : https://prove2.me/submissions/68e22c55-70e9-4f63-994d-4d7187e81d04

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_ed.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExp
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Theorems.hex_81.hex_08.Thm_PositivityTheory_RL_Fock_iota_update
import Theorems.hex_1c.hex_df.Thm_PositivityTheory_RL_Fock_pderiv_rest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap LineDeriv
open MeasureTheory Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Fock
open MvPolynomial
open scoped TensorProduct
variable (W N : Type) [Fintype W] [DecidableEq W]
variable {W N}
theorem solution [Fintype N] (P : W → MvPolynomial N ℂ) (c : W × N → ℂ) :
    ∑ w, iota W N (PiTensorProduct.tprod ℂ (Function.update P w (hop (fun l => c (w, l)) (P w)))) =
      hop c (iota W N (PiTensorProduct.tprod ℂ P)) := by
  have h : ∀ w, iota W N (PiTensorProduct.tprod ℂ P) =
      rename (Prod.mk w) (P w) * ∏ w' ∈ Finset.univ.erase w, rename (Prod.mk w') (P w') := fun w => by
    rw [← iota_update, Function.update_eq_self]
  simp only [iota_update, hop, LinearMap.smul_apply, LinearMap.sum_apply, Fintype.sum_prod_type, map_smul, map_sum,
    smul_mul_assoc, Finset.sum_mul, ← Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun l _ => ?_
  rw [h w]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe, map_sub, map_smul,
    map_mul, rename_X, pderiv_mul, pderiv_rest, pderiv_rename (Prod.mk_right_injective w), sub_mul, smul_mul_assoc,
    mul_assoc, mul_zero, add_zero]
