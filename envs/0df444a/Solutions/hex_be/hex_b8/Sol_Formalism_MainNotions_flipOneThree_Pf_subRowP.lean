-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.subRowP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:29:28.046534+00:00
-- url     : https://prove2.me/submissions/88efc1d7-8dc9-4890-b5be-5648c8b2884a

import Definitions.hex_13.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CoeffSumMonomialLinear
import Definitions.hex_00.hex_e1.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_QaWeightRowInd
import Theorems.hex_62.hex_91.Thm_Formalism_MainNotions_flipOneThree_Pf_qa_subY_X_some
import Theorems.hex_c6.hex_0a.Thm_Formalism_MainNotions_flipOneThree_Pf_qa_subY_X_none
import Theorems.hex_78.hex_d4.Thm_Formalism_MainNotions_flipOneThree_Pf_qa_subY_C
import Theorems.hex_19.hex_b1.Thm_Formalism_MainNotions_flipOneThree_Pf_qa_weight_rowInd
import Theorems.hex_8f.hex_71.Thm_Formalism_MainNotions_flipOneThree_Pf_qa_iwh_pow
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution : SubRowP := by
  classical
  intro A _ r a d v hv
  have hX : ∀ x, IsWeightedHomogeneous (rowInd a) (subY A r (X x)) (rowInd a x) := by
    intro x
    cases hm : midOf x.2 with
    | none =>
      rw [qa_subY_X_none x hm]
      exact isWeightedHomogeneous_X _ _ _
    | some j =>
      rw [qa_subY_X_some x j hm]
      refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
      have h := (isWeightedHomogeneous_C (rowInd a) (X (i, j) : MvPolynomial (Fin r × Fin r) A)).mul
        (isWeightedHomogeneous_X (MvPolynomial (Fin r × Fin r) A) (rowInd a) (x.1, midI r i))
      rw [zero_add] at h
      exact h
  have hmain : IsWeightedHomogeneous (rowInd a) (subY A r v) d := by
    rw [← support_sum_monomial_coeff v, map_sum]
    refine IsWeightedHomogeneous.sum _ _ _ fun u hu => ?_
    have hd : rowDeg u a = d := hv u (mem_support_iff.1 hu)
    have e : (monomial u (coeff u v) : MvPolynomial (Fin (r + 1 + 1) × Fin (r + 1 + 1)) A) =
        C (coeff u v) * ∏ x ∈ u.support, X x ^ u x := monomial_eq
    rw [e, map_mul (subY A r), qa_subY_C, map_prod]
    have h1 : IsWeightedHomogeneous (rowInd a) (∏ x ∈ u.support, subY A r (X x ^ u x))
        (∑ x ∈ u.support, u x • rowInd a x) :=
      IsWeightedHomogeneous.prod _ _ _ fun x _ => by
        rw [map_pow]
        exact qa_iwh_pow (hX x) (u x)
    have h2 : ∑ x ∈ u.support, u x • rowInd a x = d := by
      have h0 := qa_weight_rowInd a u
      rw [Finsupp.weight_apply] at h0
      exact h0.trans hd
    have h3 := (isWeightedHomogeneous_C (rowInd a) (C (coeff u v) : MvPolynomial (Fin r × Fin r) A)).mul h1
    rw [zero_add, h2] at h3
    exact h3
  intro u hu
  rw [← qa_weight_rowInd a u]
  exact hmain hu
end Formalism.MainNotions.flipOneThree.Pf
