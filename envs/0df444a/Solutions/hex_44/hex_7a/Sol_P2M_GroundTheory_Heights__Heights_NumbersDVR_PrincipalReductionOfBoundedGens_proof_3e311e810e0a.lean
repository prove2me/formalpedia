-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_proof_3e311e810e0a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:35:29.024225+00:00
-- url     : https://prove2.me/submissions/0f7eacce-bed6-456f-8566-4e8c06d0b171

import Mathlib
import Definitions.hex_d1.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsPowReductionCut
import Definitions.hex_fa.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPrincipalReductionOfBoundedGens
import Theorems.hex_6a.hex_19.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_toFC_surjective_b7aeaa873a52
import Theorems.hex_6d.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_toFC_eq_iff_60fadcc2222f
import Theorems.hex_fc.hex_29.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_coeff_mem_of_mem_map_9afceb7c6726
import Theorems.hex_f3.hex_97.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_exists_radical_of_finset_f3b3463b4dad
import Theorems.hex_14.hex_38.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_cls_mem_pow_3aab87a6f80b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
universe u
open Polynomial IsLocalRing
open GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
namespace GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
theorem _root_.solution : PrincipalReductionOfBoundedGens.Statement.{u} := by
  intro A _ _ _ I ⟨e, he⟩
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  have hsI : ∀ x ∈ s, x ∈ I := fun x hx => hs ▸ Ideal.subset_span hx
  obtain ⟨m, hm, c, hc, hall⟩ := exists_radical_of_finset he s hsI
  have hJ : Ideal.span {u | ∃ x ∈ I, u = cls I 1 x} ≤ (Ideal.span {cls I m c}).radical := by
    rw [Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have : I ≤ clsPreimage I 1 (Ideal.span {cls I m c}).radical := by
      conv_lhs => rw [← hs]
      rw [Ideal.span_le]
      intro y hy
      exact ⟨by rw [pow_one]; exact hsI y hy, hall y hy⟩
    exact (this hx).2
  obtain ⟨L, hL⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hJ (IsNoetherian.noetherian _)
  refine ⟨m, hm, c, hc, L, le_antisymm ?_ ?_⟩
  · refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (IsLocalRing.maximalIdeal_le_jacobson ⊥) fun x hx => ?_
    have h1 : cls I (L + m) x ∈ Ideal.span {cls I m c} :=
      hL (Ideal.pow_le_pow_right (by omega) (cls_mem_pow (L + m) hx))
    obtain ⟨f, hf⟩ := Ideal.mem_span_singleton'.1 h1
    obtain ⟨f', rfl⟩ := toFC_surjective I f
    rw [cls_of_mem hx, cls_of_mem hc, ← map_mul, toFC_eq_iff] at hf
    have h2 := coeff_mem_of_mem_map hf (L + m)
    simp only [AddSubgroupClass.coe_sub, Subalgebra.coe_mul, coeff_sub, coeff_mul_monomial,
      coeff_monomial, if_true] at h2
    refine Submodule.mem_sup.2 ⟨c * (f' : A[X]).coeff L,
      Ideal.mul_mem_mul (Ideal.mem_span_singleton_self c) ((mem_reesAlgebra_iff I _).1 f'.2 L), _, ?_,
      show c * (f' : A[X]).coeff L + (x - (f' : A[X]).coeff L * c) = x by ring⟩
    rw [Ideal.smul_eq_mul, show x - (f' : A[X]).coeff L * c = -((f' : A[X]).coeff L * c - x) by ring]
    exact neg_mem h2
  · calc Ideal.span {c} * I ^ L ≤ I ^ m * I ^ L :=
          Ideal.mul_mono_left ((Ideal.span_singleton_le_iff_mem _).2 hc)
      _ = I ^ (L + m) := by rw [pow_add, mul_comm]
end GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
