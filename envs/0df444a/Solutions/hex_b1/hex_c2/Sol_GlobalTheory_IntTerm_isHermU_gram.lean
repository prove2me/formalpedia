-- Prove2me | solution 1 for GlobalTheory.IntTerm.isHermU_gram
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:45:26.300344+00:00
-- url     : https://prove2.me/submissions/32974a09-2e1a-42d3-8c61-544e4a9d1199

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_dd.hex_ea.Thm_GlobalTheory_IntTerm_hT_eq_sum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
open Formalism.BasicNotions
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
theorem solution (V : HSpace E) : IsHermU (starRingEnd E) V.gram := by
  refine ⟨Matrix.ext fun i j => V.herm.eq _ _, isUnit_iff_ne_zero.2 fun h => ?_⟩
  obtain ⟨v, hv, e⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  have : V.frame.equivFun.symm (star v) = 0 := V.nondeg.1 _ fun y => by
    rw [hT_eq_sum]
    refine Finset.sum_eq_zero fun j _ => mul_eq_zero_of_left ?_ _
    simp only [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply, Pi.star_apply, star_star]
    exact congrFun e j
  exact hv (star_eq_zero.1 ((map_eq_zero_iff _ V.frame.equivFun.symm.injective).1 this))
