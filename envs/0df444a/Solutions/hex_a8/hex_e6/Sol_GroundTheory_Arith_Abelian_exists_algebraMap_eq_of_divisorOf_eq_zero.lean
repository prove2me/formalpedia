-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.exists_algebraMap_eq_of_divisorOf_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:05:01.295811+00:00
-- url     : https://prove2.me/submissions/2f961454-6dd6-4006-8041-cab12ddcb617

import Mathlib
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
import Definitions.hex_0d.hex_d2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KernelCard
import Definitions.hex_e4.hex_fc.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisionPoints
import Definitions.hex_73.hex_ee.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilTranslate
import Theorems.hex_22.hex_95.Thm_GroundTheory_Arith_Abelian_algebraMap_C_functionField
import Theorems.hex_b8.hex_cd.Thm_GroundTheory_Arith_Abelian_algebraMap_smul_basis
import Theorems.hex_62.hex_28.Thm_GroundTheory_Arith_Abelian_natDegree_norm_smul_basis_of_ne_zero
import Theorems.hex_09.hex_71.Thm_GroundTheory_Arith_Abelian_natDegree_norm_smul_basis_of_p_eq_zero
import Theorems.hex_e3.hex_2a.Thm_GroundTheory_Arith_Abelian_natDegree_norm_smul_basis_of_q_eq_zero
import Theorems.hex_ee.hex_75.Thm_GroundTheory_Arith_Abelian_ordInfty_algebraMap
import Theorems.hex_aa.hex_9e.Thm_GroundTheory_Arith_Abelian_ordPoint_zero
import Theorems.hex_6c.hex_4b.Thm_GroundTheory_Arith_Abelian_valuation_eq_exp_neg_ordAtIdeal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain WithZero
universe u
variable {F : Type u} [Field F] [DecidableEq F] [IsAlgClosed F] (W : WeierstrassCurve F)
  [W.IsElliptic]
local notation "ι" => algebraMap F W.toAffine.FunctionField
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {f : W.toAffine.FunctionField} (hf : f ≠ 0)
    (h : divisorOf W f = 0) : ∃ c : F, ι c = f := by
  have hint : f ∈ (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField).range := by
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro v
    have h0 : ordAtIdeal W v f = 0 := by
      rw [← divisorOf_pointOfIdeal, h, Finsupp.zero_apply]
    rw [valuation_eq_exp_neg_ordAtIdeal W v hf, h0, neg_zero, exp_zero]
  obtain ⟨a, rfl⟩ := hint
  have ha : a ≠ 0 := by
    rintro rfl
    exact hf (map_zero _)
  have hinf : ordInfty W (algebraMap _ W.toAffine.FunctionField a) = 0 := by
    rw [← ordPoint_zero, ← divisorOf_apply, h, Finsupp.zero_apply]
  rw [ordInfty_algebraMap W ha, neg_eq_zero, Nat.cast_eq_zero] at hinf
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq a
  by_cases hq : q = 0
  · subst hq
    have h2 := natDegree_norm_smul_basis_of_q_eq_zero (W := W) (p := p)
    rw [hinf] at h2
    have hp0 : p.natDegree = 0 := by omega
    rw [natDegree_eq_zero] at hp0
    obtain ⟨c, rfl⟩ := hp0
    refine ⟨c, ?_⟩
    rw [algebraMap_smul_basis, map_zero, zero_mul, add_zero, ← algebraMap_C_functionField]
  · exfalso
    by_cases hp : p = 0
    · subst hp
      have h2 := natDegree_norm_smul_basis_of_p_eq_zero (W := W) hq
      have h3 : 2 * q.natDegree + 3 = 0 := h2.symm.trans hinf
      omega
    · have h2 := natDegree_norm_smul_basis_of_ne_zero (W := W) hp hq
      have h3 : max (2 * p.natDegree) (2 * q.natDegree + 3) = 0 := h2.symm.trans hinf
      have h4 := le_max_right (2 * p.natDegree) (2 * q.natDegree + 3)
      omega
end GroundTheory.Arith.Abelian
