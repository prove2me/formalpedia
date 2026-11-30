-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.generator_path_homogeneous_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:02:57.461128+00:00
-- url     : https://prove2.me/submissions/bdbcd3f8-4154-49d5-aa1e-be3f65edddc5

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_b0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LetterWeightPos
import Theorems.hex_8d.hex_5c.Thm_Formalism_MainNotions_G_symbolGeneratorData_weighted_component_prod_lowest
import Theorems.hex_2b.hex_2c.Thm_Formalism_MainNotions_G_symbolGeneratorData_letter_weight_strictAnti
import Theorems.hex_79.hex_20.Thm_Formalism_MainNotions_G_symbolGeneratorData_letter_weight_pos
import Theorems.hex_e7.hex_be.Thm_Formalism_MainNotions_G_symbolGeneratorData_segment_substitution_weighted_homog
import Theorems.hex_a7.hex_f7.Thm_Formalism_MainNotions_G_symbolGeneratorData_segment_count_add_rank_le
import Theorems.hex_00.hex_80.Thm_Formalism_MainNotions_G_symbolGeneratorData_one_lt_prime
import Theorems.hex_54.hex_54.Thm_Formalism_MainNotions_G_symbolGeneratorData_key_polynomial_leading_part
import Theorems.hex_42.hex_ac.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_IT_one
import Theorems.hex_fe.hex_05.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_leading_part_normal_degree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hB2 : Formalism.MainNotions.SourceCleaning.admB2 D) (hB3 : Formalism.MainNotions.SourceCleaning.admB3 D)
    (hC1 : Formalism.MainNotions.SourceCleaning.CoefficientValuationLemma D) : GeneratorImageIsSymbol := by
  intro p n' r K _ _ _ _ O _ _ _ _ Cx j P hP
  obtain ⟨B, Pth, nu, ka, I', I'', hmu, hI', hI'', rfl⟩ := hP
  have hn : Even n' := Cx.hH.2.2.2.2
  obtain ⟨_, h3, _⟩ := hB3 p O Cx.S (Mj Cx.Fr j) r K (LLs Cx.Fr j).toLetters B (omL Cx.Fr j p) (segment_count_add_rank_le Cx j)
    (letter_weight_strictAnti Cx.Fr j p (one_lt_prime Cx)) (letter_weight_pos Cx.Fr j p (one_lt_prime Cx)) {(nu, ka)}
    (by
      intro q hq
      rw [Set.mem_singleton_iff] at hq
      subst hq
      exact ⟨Pth, hmu⟩)
  obtain ⟨I, _, hI⟩ := h3 (nu, ka) (Set.mem_singleton _) I' I'' hI' hI''
  have hI2 : weightedHomogeneousComponent (symWt (r := r) (K := K) (LLs Cx.Fr j).toLetters (omL Cx.Fr j p))
      (∑ c ∈ colRange Pth.mu, oc (omL Cx.Fr j p) Pth.mu c) (Psi O Pth.mu I) =
        PsiPl O nu I' * PsiTan O ka I'' := by
    rw [hmu]; exact hI
  have hb2 := fun c : ℤ => hB2 p O Cx.S (Mj Cx.Fr j) r K (LLs Cx.Fr j).toLetters B (omL Cx.Fr j p) (segment_count_add_rank_le Cx j)
    (letter_weight_strictAnti Cx.Fr j p (one_lt_prime Cx)) (letter_weight_pos Cx.Fr j p (one_lt_prime Cx)) Pth c (I c)
  have hprod := (weighted_component_prod_lowest (symWt (r := r) (K := K) (LLs Cx.Fr j).toLetters (omL Cx.Fr j p)) (colRange Pth.mu)
    (fun c => Kcol O Pth.mu c (Mj Cx.Fr j) (I c)) (fun c => oc (omL Cx.Fr j p) Pth.mu c)
    (fun c _ => (hb2 c).1)).2
  have hPsi : PsiPl O nu I' * PsiTan O ka I'' = ∏ c ∈ colRange Pth.mu, plTanCol O Pth.mu c (I c) := by
    rw [← hI2]
    unfold Psi
    rw [hprod]
    exact Finset.prod_congr rfl fun c _ => (hb2 c).2
  refine ⟨∑ c ∈ colRange Pth.mu, oc (omL Cx.Fr j p) Pth.mu c, ?_, ?_⟩
  · have hWH : IsWeightedHomogeneous (symWt (r := r) (K := K) (LLs Cx.Fr j).toLetters (omL Cx.Fr j p))
        (PsiPl O nu I' * PsiTan O ka I'') (∑ c ∈ colRange Pth.mu, oc (omL Cx.Fr j p) Pth.mu c) := by
      rw [← hI2]; exact weightedHomogeneousComponent_isWeightedHomogeneous _ _
    have h1 := leading_part_normal_degree r _ (1 : KK O) _ (segment_substitution_weighted_homog Cx.Fr j p K O hn _ _ hWH)
    rw [C_1, one_mul] at h1
    exact h1
  · rw [hPsi]
    exact AddSubmonoid.subset_closure
      ⟨_, 1, key_polynomial_leading_part Cx j D hB2 hC1 B Pth I (colRange Pth.mu), bc_IT_one, (mul_one _).symm⟩
end Formalism.MainNotions.G.symbolGeneratorData
