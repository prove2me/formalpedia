-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DualStackedGraphHorizontal_proof_ae447901cdbb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:20:51.272677+00:00
-- url     : https://prove2.me/submissions/0895a0a5-c599-4df8-9284-3d3f979c748f

import Mathlib
import Definitions.hex_fe.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedGraph
import Definitions.hex_dd.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopSimpleStacked
import Definitions.hex_85.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphHorizontal
import Theorems.hex_df.hex_24.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_mul_mem_of_mem_sup_22b44c07e7d6
import Theorems.hex_c1.hex_df.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_multAt_eq_of_mul_mem_fe78fe3677c7
import Theorems.hex_fe.hex_26.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_mem_minimalPrimes_of_mul_mem_ea85bd56ffa1
import Theorems.hex_f8.hex_76.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_mul_mem_sup_first_8070d2f10e9b
import Theorems.hex_98.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_mul_mem_sup_second_bfd31cce2a4a
import Theorems.hex_3f.hex_60.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphHorizontal_C_mul_first_not_mem_a0273aca89ef
import Theorems.hex_29.hex_8e.Thm_GroundTheory_Arith_Iwasawa_IsDistinguished_ne_zero
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial
noncomputable section
open StackedGraphHorizontal
namespace GroundTheory.Heights₂.Heights
namespace DualStackedGraphHorizontal
theorem _root_.solution : DualStackedGraphHorizontal.Statement := by
  intro K _ _ i F F' T _ _ b b' a _ hab t W hhor
  have ha : ∀ t, a t ≠ 0 := by
    intro t h0
    apply b.ne_zero t
    apply Subtype.ext
    rw [hab t, h0, zero_smul]
    rfl
  have key : W.IsPrime → stackedGraph b' a ≤ W → IsRelevant W →
      ∃ s s' : MRing (stackedBlocks T), s ∉ W ∧ s' ∉ W ∧
        s * (C (a t) * graphFirst (T := T) t) ∈ stackedGraph b' a ⊔ Ideal.span {graphSecond (T := T) t} ∧
        s' * graphSecond (T := T) t ∈ stackedGraph b' a ⊔ Ideal.span {C (a t) * graphFirst (T := T) t} := by
    intro hW hΓ hrel
    obtain ⟨j, hj⟩ := hrel (Sum.inl ())
    obtain ⟨l, hl⟩ := hrel (Sum.inr ())
    exact ⟨graphSecond (T := T) l, C (a l) * graphFirst (T := T) l, hl, C_mul_first_not_mem ha hW hhor hΓ hj hl,
      mul_mem_sup_second _ a l t, mul_mem_sup_first _ a l t⟩
  refine ⟨⟨fun hW => ?_, fun hW => ?_⟩, fun hW => ?_⟩
  · obtain ⟨s, s', hs, hs', hsg, hsf⟩ := key hW.1.1.1 (le_sup_left.trans hW.1.1.2) hW.2
    exact ⟨mem_minimalPrimes_of_mul_mem hs hs' hsg hsf hW.1, hW.2⟩
  · obtain ⟨s, s', hs, hs', hsg, hsf⟩ := key hW.1.1.1 (le_sup_left.trans hW.1.1.2) hW.2
    exact ⟨mem_minimalPrimes_of_mul_mem hs' hs hsf hsg hW.1, hW.2⟩
  · obtain ⟨s, s', hs, hs', hsg, hsf⟩ := key hW.1.1.1 (le_sup_left.trans hW.1.1.2) hW.2
    rw [multAt_eq_of_mul_mem le_sup_left hs (mul_mem_of_mem_sup hsg),
      multAt_eq_of_mul_mem (le_sup_left : stackedGraph b' a ⊔ Ideal.span {C (a t) * graphFirst (T := T) t} ≤ _) hs'
        (mul_mem_of_mem_sup hsf), sup_right_comm]
end DualStackedGraphHorizontal
end GroundTheory.Heights₂.Heights
