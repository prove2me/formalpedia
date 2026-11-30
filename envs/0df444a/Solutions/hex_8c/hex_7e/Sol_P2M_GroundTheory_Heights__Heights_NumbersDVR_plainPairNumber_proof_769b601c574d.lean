-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_proof_769b601c574d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:22:33.332804+00:00
-- url     : https://prove2.me/submissions/bb379060-f372-4853-9125-c992be5fc2a7

import Mathlib
import Definitions.hex_87.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitTer
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_c9.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPairNum
import Theorems.hex_06.hex_05.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classNum_perm_2e9b26700be7
import Theorems.hex_6e.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classNum_rename_eb752091a31d
import Theorems.hex_25.hex_61.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classList_sum_single_cf237c2966f3
import Theorems.hex_0e.hex_28.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classNum_mul_monomial_816929737c4b
import Theorems.hex_ab.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_rename_divDiff_castAdd_1dff904e2a4b
import Theorems.hex_71.hex_88.Thm_GroundTheory_Arith_Iwasawa_IsDistinguished_mul
import Theorems.hex_53.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_pairNum_eq_5208b844af2e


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.plainPairNumber
namespace GroundTheory.Heights₂.Heights.NumbersDVR.plainPairNumber
theorem _root_.solution : plainPairNumber.Statement.{u} := by
  intro O _ _ _ K _ _ ι _ P d N x x' f g m G hG Q hQ
  have hH : (rename (Fin.castAdd Q.length) G * rename (Fin.natAdd N) (∏ j : Fin Q.length, X j) :
      MvPolynomial (Fin (N + Q.length)) ℤ).IsHomogeneous (d + 1) := by
    have h2 : (∏ j : Fin Q.length, (X j : MvPolynomial (Fin Q.length) ℤ)).IsHomogeneous
        Q.length := by
      simpa using IsHomogeneous.prod Finset.univ (fun j => (X j : MvPolynomial (Fin Q.length) ℤ))
        (fun _ => 1) fun j _ => isHomogeneous_X ℤ j
    have h3 := (hG.rename_isHomogeneous (f := Fin.castAdd Q.length)).mul
      (h2.rename_isHomogeneous (f := Fin.natAdd N))
    rwa [show m + Q.length = d + 1 by omega] at h3
  rw [BundleExamples.pairNum_eq P d _ _ _ _ hH]
  unfold pairNum
  have hr : ratDiv P 1 1 = fun _ => 0 := funext fun W => sub_self _
  have hz : ∀ n : Ideal (MRing ι O) → ℤ, cycEval n (fun _ => 0) = 0 := by
    intro n
    simp [cycEval]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, hr, hz, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  funext W
  have hm : (∏ j : Fin Q.length, (X (Sum.inl (Fin.natAdd N j)) :
      MvPolynomial (Fin (N + Q.length) ⊕ Fin (N + Q.length)) ℤ)) =
      monomial (∑ j : Fin Q.length, Finsupp.single (Sum.inl (Fin.natAdd N j)) 1) 1 := by
    rw [monomial_sum_one]
    rfl
  rw [rename_divDiff_castAdd, hm, classNum_mul_monomial, classNum_rename _ (Sum.map_injective.mpr
      ⟨Fin.castAdd_injective _ _, Fin.castAdd_injective _ _⟩)]
  have hcls : Sum.elim (Fin.append x Q.get) (Fin.append x' Q.get) ∘
      Sum.map (Fin.castAdd Q.length) (Fin.castAdd Q.length) = Sum.elim x x' := by
    funext p
    cases p <;> simp [Fin.append_left]
  rw [hcls]
  refine classNum_perm _ _ ?_ W
  rw [List.append_nil]
  refine (classList_sum_single _ _).trans (List.Perm.of_eq ?_)
  simp [Fin.append_right]
end GroundTheory.Heights₂.Heights.NumbersDVR.plainPairNumber
