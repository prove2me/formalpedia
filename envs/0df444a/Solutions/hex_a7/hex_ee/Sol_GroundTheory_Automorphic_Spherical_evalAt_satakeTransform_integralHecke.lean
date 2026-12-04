-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.evalAt_satakeTransform_integralHecke
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:41:16.666913+00:00
-- url     : https://prove2.me/submissions/71b1bbe7-5866-4c8f-8afe-08629ae71165

import Mathlib
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Definitions.hex_ec.hex_86.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedDegree
import Definitions.hex_87.hex_42.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedCosets
import Theorems.hex_53.hex_c2.Thm_GroundTheory_Automorphic_Spherical_natCard_normalData
import Theorems.hex_bb.hex_ad.Thm_GroundTheory_Automorphic_Spherical_two_mul_sum_upperPairs_sub_rhoPair
import Theorems.hex_87.hex_11.Thm_GroundTheory_Automorphic_Spherical_satake_integralHecke
import Theorems.hex_a2.hex_19.Thm_GroundTheory_Automorphic_Spherical_evalAt_normalize
import Theorems.hex_86.hex_74.Thm_GroundTheory_Automorphic_Spherical_evalAt_single
import Theorems.hex_2d.hex_ba.Thm_GroundTheory_Automorphic_Spherical_monomialChar_halfPoint
import Theorems.hex_cb.hex_81.Thm_GroundTheory_Automorphic_Spherical_satakeTransform_apply
import Theorems.hex_46.hex_88.Thm_GroundTheory_Automorphic_Spherical_sqrtQ_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra
open ValuativeRel (valuation)
open scoped ValuativeRel Pointwise
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "ϖ" => (GLnLocal.uniformizer F : F)
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (z : Fin n → ℂˣ) (k : ℕ) :
    evalAt z (satakeTransform μ (integralHecke μ k)) =
      (μ.real (integralGL F n : Set (GL (Fin n) F)) : ℂ) * sqrtQ F ^ (((n : ℤ) - 1) * k) *
        ∑ l ∈ Finset.Nat.antidiagonalTuple n k, ∏ i, (z i : ℂ) ^ l i := by
  rw [satakeTransform_apply, evalAt_normalize, satake_integralHecke, map_smul, map_sum,
    smul_eq_mul, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlk := Finset.Nat.mem_antidiagonalTuple.1 hl
  rw [map_smul, evalAt_single, one_mul, map_mul, monomialChar_halfPoint, natCard_normalData,
    halfModulus_eq, smul_eq_mul]
  have hz : monomialChar (fun i => (l i : ℤ)) z = ∏ i, (z i : ℂ) ^ l i := by
    rw [monomialChar_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Units.val_zpow_eq_zpow_val, zpow_natCast]
  rw [hz]
  have hq : ((qF F ^ ∑ p : UpperPairs n, l p.1.1 : ℕ) : ℂ) =
      sqrtQ F ^ (2 * (∑ p : UpperPairs n, (l p.1.1 : ℤ))) := by
    push_cast
    rw [← sqrtQ_sq, ← pow_mul, ← zpow_natCast]
    push_cast
    rfl
  have hexp := two_mul_sum_upperPairs_sub_rhoPair l
  rw [hq, show sqrtQ F ^ (((n : ℤ) - 1) * k) = sqrtQ F ^ (2 * (∑ p : UpperPairs n, (l p.1.1 : ℤ))) *
      sqrtQ F ^ (-rhoPair (fun i => (l i : ℤ))) by
    rw [← zpow_add₀ (sqrtQ_ne_zero (F := F)), ← sub_eq_add_neg, hexp, ← hlk]
    push_cast
    rfl]
  ring
end GroundTheory.Automorphic.Spherical
