-- Prove2me | solution 1 for GlobalTheory.T.indefinite_unitary_lie_orthonormal_bases_props
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:15:40.002919+00:00
-- url     : https://prove2.me/submissions/46529a46-6598-466c-a639-445997e41b5c

import Mathlib
import Definitions.hex_42.hex_60.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IndefiniteUnitaryLieOrthonormalBasesProps
import Definitions.hex_2d.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InvSqrtTwo
import Definitions.hex_1a.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IndefiniteUnitaryLieOrthonormalBasesPropsStatement
import Theorems.hex_1b.hex_76.Thm_GlobalTheory_TypeSum_CasBasisFacts_casimir_unit_i_skew_diff_hermitian
import Theorems.hex_96.hex_96.Thm_GlobalTheory_TypeSum_CasBasisFacts_casimir_unit_i_sym_sum_hs_le_one
import Theorems.hex_58.hex_46.Thm_GlobalTheory_TypeSum_CasBasisFacts_casimir_unit_i_sym_sum_skewHermitian
import Theorems.hex_aa.hex_3e.Thm_GlobalTheory_TypeSum_CasBasisFacts_casimir_unit_skew_diff_hs_le_one
import Theorems.hex_b0.hex_51.Thm_GlobalTheory_TypeSum_CasBasisFacts_casimir_unit_skew_diff_skewHermitian
import Theorems.hex_87.hex_c9.Thm_GlobalTheory_TypeSum_CasBasisFacts_casimir_unit_sym_sum_hermitian
import Theorems.hex_ee.hex_b4.Thm_GlobalTheory_TypeSum_CasBasisFacts_i_smul_diag_casimir_unit_hs_le_one
import Theorems.hex_3b.hex_45.Thm_GlobalTheory_TypeSum_CasBasisFacts_i_smul_diag_casimir_unit_mem_indefinite_lie
import Theorems.hex_ba.hex_47.Thm_GlobalTheory_TypeSum_CasBasisFacts_i_smul_diag_casimir_unit_skewHermitian
import Theorems.hex_9e.hex_8a.Thm_GlobalTheory_TypeSum_CasBasisFacts_opp_sign_casimir_i_skew_sum_mem_indefinite_lie
import Theorems.hex_8d.hex_3a.Thm_GlobalTheory_TypeSum_CasBasisFacts_opp_sign_casimir_sym_sum_mem_indefinite_lie
import Theorems.hex_5f.hex_47.Thm_GlobalTheory_TypeSum_CasBasisFacts_same_sign_casimir_i_sym_sum_mem_indefinite_lie
import Theorems.hex_d4.hex_e9.Thm_GlobalTheory_TypeSum_CasBasisFacts_same_sign_casimir_skew_sum_mem_indefinite_lie
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace
namespace GlobalTheory.TypeSum.CasBasisFacts
variable {n : ℕ}
lemma mem_pairs {ε : Fin n → Bool} {same : Bool} {a b : Fin n} (h : (a, b) ∈ pairs ε same) :
    a ≠ b ∧ ((ε a = ε b) ↔ same = true) := by
  simp only [pairs, List.mem_filter, List.pair_mem_product, List.mem_finRange, true_and,
    Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨ne_of_lt h.1, ?_⟩
  have h2 := h.2
  cases same <;> cases hx : ε a <;> cases hy : ε b <;> simp_all
end GlobalTheory.TypeSum.CasBasisFacts
end
section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace
open GlobalTheory.TypeSum.CasBasisFacts
theorem GlobalTheory.TypeSum.CasBasis.bases_mem_lie : ∀ (n : ℕ) (ε : Fin n → Bool),
    (∀ i, kB ε i ∈ lieSet ε ∧ (kB ε i)ᴴ = -kB ε i ∧ hs (kB ε i) ≤ 1) ∧
      ∀ b, pB ε b ∈ lieSet ε ∧ (pB ε b)ᴴ = pB ε b := by
  intro n ε
  constructor
  · intro i
    have hm : kB ε i ∈ kList ε := List.get_mem _ _
    generalize kB ε i = X at hm ⊢
    simp only [kList, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with ⟨a, -, rfl⟩ | ⟨⟨a, b⟩, hp, rfl | rfl⟩
    · exact ⟨i_smul_diag_casimir_unit_mem_indefinite_lie ε a, i_smul_diag_casimir_unit_skewHermitian a, i_smul_diag_casimir_unit_hs_le_one a⟩
    · obtain ⟨hab, he⟩ := mem_pairs hp
      exact ⟨same_sign_casimir_skew_sum_mem_indefinite_lie ε a b hab (he.2 rfl), casimir_unit_skew_diff_skewHermitian a b, casimir_unit_skew_diff_hs_le_one a b hab⟩
    · obtain ⟨hab, he⟩ := mem_pairs hp
      exact ⟨same_sign_casimir_i_sym_sum_mem_indefinite_lie ε a b hab (he.2 rfl), casimir_unit_i_sym_sum_skewHermitian a b, casimir_unit_i_sym_sum_hs_le_one a b hab⟩
  · intro i
    have hm : pB ε i ∈ pList ε := List.get_mem _ _
    generalize pB ε i = X at hm ⊢
    simp only [pList, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨⟨a, b⟩, hp, rfl | rfl⟩
    · obtain ⟨hab, he⟩ := mem_pairs hp
      exact ⟨opp_sign_casimir_sym_sum_mem_indefinite_lie ε a b hab (fun h => by simpa using he.1 h), casimir_unit_sym_sum_hermitian a b⟩
    · obtain ⟨hab, he⟩ := mem_pairs hp
      exact ⟨opp_sign_casimir_i_skew_sum_mem_indefinite_lie ε a b hab (fun h => by simpa using he.1 h), casimir_unit_i_skew_diff_hermitian a b⟩
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
theorem solution : ∀ (n : ℕ) (ε : Fin n → Bool), (∀ i, kB ε i ∈ lieSet ε ∧ (kB ε i)ᴴ = -kB ε i ∧ hs (kB ε i) ≤ 1) ∧ ∀ b, pB ε b ∈ lieSet ε ∧ (pB ε b)ᴴ = pB ε b := by
  first | exact @GlobalTheory.TypeSum.CasBasis.bases_mem_lie | exact GlobalTheory.TypeSum.CasBasis.bases_mem_lie | (intros; apply GlobalTheory.TypeSum.CasBasis.bases_mem_lie <;> assumption)
