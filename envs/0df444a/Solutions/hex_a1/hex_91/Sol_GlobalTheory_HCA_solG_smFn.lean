-- Prove2me | solution 1 for GlobalTheory.HCA.solG_smFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:43:53.608574+00:00
-- url     : https://prove2.me/submissions/4a2d0943-ca2f-464b-b398-94a38e476cdc

import Mathlib
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsExpLieAlgebraComplexUnits
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_26.hex_af.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_ExpHaar
import Definitions.hex_81.hex_56.Def_GroundTheory_AutomorphicForms_HarishChandraInvariance_Compact
import Definitions.hex_47.hex_d4.Def_GroundTheory_AutomorphicForms_DixmierMalliavin
import Definitions.hex_16.hex_b9.Def_GroundTheory_AutomorphicForms_GKModules_ParametricIntegral
import Definitions.hex_47.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivWordLeIntegralOfAevalCasimirEqZeroStatement
import Definitions.hex_3c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftTranslateSmoothCommuteLeftInvariantOpsStatement
import Definitions.hex_fd.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaplacePolynomialKernelDerivativeWordsFamily
import Theorems.hex_da.hex_f8.Thm_GlobalTheory_HCA_solGFam_foldr_rightDeriv_leftTranslate
import Theorems.hex_8e.hex_d1.Thm_GlobalTheory_HCA_solGFam_isSmoothFun_foldr_rightDeriv
import Theorems.hex_96.hex_0a.Thm_GlobalTheory_HCA_solGFam_foldr_rightDeriv_smul_add
import Theorems.hex_27.hex_3f.Thm_GlobalTheory_HCA_mem_solG
import Theorems.hex_ef.hex_e3.Thm_GlobalTheory_T_exists_compact_derivWord_bound_of_aeval_casimir
import Theorems.hex_6b.hex_97.Thm_GlobalTheory_T_leftTranslate_smooth_commute_leftInvariantOps
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_79.hex_6f.Thm_GroundTheory_Automorphic_conjCME_apply
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.conjCME_apply
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a



set_option autoImplicit false
open GlobalTheory.HCA MeasureTheory GroundTheory.Automorphic
open scoped ContDiff
namespace GlobalTheory.HCA
theorem _root_.solution : ∀ (𝔸 : Type) [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] (G : Subgroup 𝔸ˣ) (𝔤 : Submodule ℝ 𝔸) (h : IsExpLieAlgebra G 𝔤) (d : ℕ) (b : Module.Basis (Fin d) ℝ 𝔤) (P : Polynomial ℂ), P.Monic → ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G), μ.IsHaarMeasure → (∀ f ∈ solG h b P, Continuous f) ∧ (∀ f ∈ solG h b P, ∀ g, (fun y => f (g * y)) ∈ solG h b P) ∧ ∃ K : Set G, IsCompact K ∧ ∀ l₀ : List 𝔤, SmFn h b μ (solG h b P) K fun l f => (l.map b ++ l₀).foldr h.rightDeriv f 1 := by
  intro 𝔸 _ _ _ _ G 𝔤 h d b P hP _ _ μ hμ
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨hs, -⟩ := (mem_solG h b).1 hf
    letI := h.chartedSpace
    exact ContMDiff.continuous hs
  · intro f hf g
    obtain ⟨hs, h0⟩ := (mem_solG h b).1 hf
    obtain ⟨f', hf'1, hf'2⟩ := GlobalTheory.T.leftTranslate_smooth_commute_leftInvariantOps 𝔸 G 𝔤 h ⟨f, hs⟩ g
    have hΔ : (∑ i, h.rightDerivEnd (F := ℂ) (b i) * h.rightDerivEnd (F := ℂ) (b i)) ∈
        Algebra.adjoin ℂ (Set.range (h.rightDerivEnd (F := ℂ))) :=
      Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _
        (Algebra.subset_adjoin ⟨b i, rfl⟩) (Algebra.subset_adjoin ⟨b i, rfl⟩)
    have hT : Polynomial.aeval (∑ i, h.rightDerivEnd (F := ℂ) (b i) * h.rightDerivEnd (F := ℂ) (b i)) P ∈
        Algebra.adjoin ℂ (Set.range (h.rightDerivEnd (F := ℂ))) :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 hΔ) (Polynomial.aeval_mem_adjoin_singleton ℂ _)
    have e : (f' : G → ℂ) = fun y => f (g * y) := funext hf'1
    rw [mem_solG]
    refine ⟨e ▸ f'.2, ?_⟩
    have hf'eq : (⟨fun y => f (g * y), e ▸ f'.2⟩ : h.smoothFuns (F := ℂ)) = f' := Subtype.ext e.symm
    rw [hf'eq]
    ext y
    rw [hf'2 _ hT y, h0]
    rfl
  · obtain ⟨K, hK, hC⟩ := GlobalTheory.T.exists_compact_derivWord_bound_of_aeval_casimir 𝔸 G 𝔤 h d b P hP μ hμ
    refine ⟨K, hK, fun l₀ => ⟨?_, ?_, ?_⟩⟩
    · intro l f hf f' hf' c
      obtain ⟨hs, -⟩ := (mem_solG h b).1 hf
      obtain ⟨hs', -⟩ := (mem_solG h b).1 hf'
      simp only [GlobalTheory.HCA.solGFam_foldr_rightDeriv_smul_add h _ hs hs' c, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · intro l
      obtain ⟨C, hC'⟩ := hC (l.map b ++ l₀)
      refine ⟨C, fun f hf => ?_⟩
      obtain ⟨hs, h0⟩ := (mem_solG h b).1 hf
      exact hC' ⟨f, hs⟩ h0
    · intro l i f hf
      obtain ⟨hs, -⟩ := (mem_solG h b).1 hf
      have hL := GlobalTheory.HCA.solGFam_isSmoothFun_foldr_rightDeriv h (l.map b ++ l₀) hs
      have hd := h.hasDerivAt_rightDeriv hL (b i) 1
      simp only [List.map_cons, List.cons_append, List.foldr_cons]
      refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      simp only [GlobalTheory.HCA.solGFam_foldr_rightDeriv_leftTranslate h, mul_one, one_mul]
end GlobalTheory.HCA
