-- Prove2me | solution 1 for GlobalTheory.SeqCx.linkExact_of_stableRangeLe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:40:11.587258+00:00
-- url     : https://prove2.me/submissions/39862926-d7e0-4757-8723-13e7eadafee4

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_07.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_StabDirectedSystem
import Definitions.hex_ee.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_LinkExactLowAddOneOfLinkExactAff
import Definitions.hex_39.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExactAtLinkNilCoordSubspaceUnionTranslate
import Definitions.hex_4f.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExactAtLinkInSuccUnionTranslateOfNeNil
import Definitions.hex_89.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsMemTranslateUnimodularPairOfStableRangeLe
import Definitions.hex_46.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_LinksUnimodularSeqExactInStableRange
import Theorems.hex_e6.hex_fb.Thm_GlobalTheory_T_exactAt_linkIn_succ_union_translate_of_ne_nil
import Theorems.hex_27.hex_c2.Thm_GlobalTheory_T_exactAt_link_nil_coordSubspace_union_translate
import Theorems.hex_03.hex_7f.Thm_GlobalTheory_T_exists_mem_translate_unimodular_pair_of_stableRangeLe
import Theorems.hex_e0.hex_43.Thm_GlobalTheory_T_linkExactLow_add_one_of_linkExactAff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open GlobalTheory.SeqCx Matrix UpperTheory.V.KL
private theorem exactAt_zero_of_singleton_mem' {V : Type} (F : Set (List V)) (x : V) (hx : [x] ∈ F) :
    ExactAt F 0 := by
  intro c hc _
  have hc' := (Finsupp.mem_supported _ _).mp hc
  refine ⟨Finsupp.single [x] (c []), ?_, ?_⟩
  · rw [chains, Finsupp.mem_supported]
    intro l hl
    have hl' := Finsupp.support_single_subset hl
    simp only [Finset.mem_singleton] at hl'
    subst hl'
    exact ⟨hx, rfl⟩
  · have hcs : c = Finsupp.single [] (c []) := by
      ext l
      by_cases hl : l = []
      · subst hl
        simp
      · rw [Finsupp.single_apply, if_neg (Ne.symm hl)]
        by_contra hne
        have hmem := hc' (Finsupp.mem_support_iff.mpr hne)
        exact hl (List.length_eq_zero_iff.mp hmem.2)
    rw [bd, Finsupp.linearCombination_single]
    conv_rhs => rw [hcs]
    simp
section
open GlobalTheory.SeqCx Matrix UpperTheory.V.KL
end
end

set_option autoImplicit false
open GlobalTheory.SeqCx Matrix UpperTheory.V.KL
namespace GlobalTheory.SeqCx
theorem _root_.solution : ∀ (R : Type) [CommRing R] (s : ℕ), StableRangeLe R s → 1 ≤ s →
    ∀ n : ℕ, LinkExactLow R s n ∧ LinkExactAff R s n := by
  intro R _ s h hs n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro τ _ p hp
      omega
    · intro j hj τ hτ p hp
      cases τ with
      | nil =>
        exact GlobalTheory.T.exactAt_link_nil_coordSubspace_union_translate R s 0 (fun τ _ p hp => by omega) j hj p (by simpa using hp)
      | cons v τ =>
        simp at hp
        omega
  | succ n ih =>
    obtain ⟨_, hA⟩ := ih
    have hL' : LinkExactLow R s (n + 1) := GlobalTheory.T.linkExactLow_add_one_of_linkExactAff R s n hA
    refine ⟨hL', ?_⟩
    intro j hj τ hτ p hp
    cases τ with
    | nil =>
      exact GlobalTheory.T.exactAt_link_nil_coordSubspace_union_translate R s (n + 1) hL' j hj p (by simpa using hp)
    | cons v τ =>
      by_cases hsn : s ≤ n
      · exact GlobalTheory.T.exactAt_linkIn_succ_union_translate_of_ne_nil R s h n hsn hA j hj (v :: τ) hτ (List.cons_ne_nil _ _) p hp
      · simp only [List.length_cons] at hp
        have hp0 : p = 0 := by omega
        have hτ0 : τ = [] := List.length_eq_zero_iff.mp (by omega)
        subst hp0
        subst hτ0
        obtain ⟨x, hx, hvx⟩ := GlobalTheory.T.exists_mem_translate_unimodular_pair_of_stableRangeLe R s h (n + 1) j (by omega) hj v hτ
        exact exactAt_zero_of_singleton_mem' _ x ⟨fun y hy => by
          simp only [List.mem_singleton] at hy
          subst hy
          exact Or.inr hx, by simpa using hvx⟩
end GlobalTheory.SeqCx
