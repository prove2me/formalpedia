-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LChain2.family_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:38:15.72415+00:00
-- url     : https://prove2.me/submissions/f3ad08fb-0201-483b-bcc6-a5c82fe224b4

import Definitions.hex_f9.hex_bc.Def_Formalism_SizeWindowBrackets_Chain2aCoreNoAnalytic
import Definitions.hex_6e.hex_a6.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PChain
import Definitions.hex_2e.hex_29.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SlopeInequalityOfLattices
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_74.hex_45.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_AdmissibleSchurLemma
import Definitions.hex_76.hex_2f.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_OneLeThresholdMulPowers
import Definitions.hex_b2.hex_38.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_StronglyIrreducible
import Definitions.hex_3c.hex_be.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ProjectiveLines
import Definitions.hex_77.hex_1c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SlopeIneqMean
import Definitions.hex_18.hex_f8.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_HtGram
import Definitions.hex_13.hex_a3.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_PolygonSlopeSum
import Definitions.hex_95.hex_65.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SizeMu
import Definitions.hex_47.hex_6b.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ChainLatticeSizesModelEventually
import Theorems.hex_4d.hex_eb.Thm_Formalism_LFunctionChainParameters_LChain2_lE_nonneg
import Theorems.hex_99.hex_06.Thm_Formalism_LFunctionChainParameters_LChain2_sum_log_norm_over_prime
import Theorems.hex_69.hex_2a.Thm_Formalism_LFunctionChainParameters_LChain2_mem_plOver
import Theorems.hex_a7.hex_21.Thm_Formalism_LFunctionChainParameters_LChain2_twist_vector_div_ramification
import Theorems.hex_ea.hex_ed.Thm_Formalism_LFunctionChainParameters_LChain2_model_card
import Theorems.hex_1e.hex_2c.Thm_Formalism_LFunctionChainParameters_LChain2_model_lat
import Theorems.hex_14.hex_ec.Thm_Formalism_LFunctionChainParameters_LChain2_exists_place
import Theorems.hex_b7.hex_f3.Thm_Formalism_LFunctionChainParameters_LChain2_model_place
import Theorems.hex_86.hex_64.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_hsg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField Matrix
open Formalism.HN
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LChain2
open Formalism Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
namespace Formalism.LFunctionChainParameters.LChain2
theorem _root_.solution : FamModel := by
  intro K _ _ _ _ v m f T p₁ t₁ Mw bb sg hb hm hf hTp hp hne hT4 hsmall hTa hsg hsg20 hMw
  have hT : 4 ≤ T := by omega
  obtain ⟨ha, hab, hcard⟩ := model_card f T hT
  have hlt : (T - 2) ^ f < (T - 1) ^ f := Nat.pow_lt_pow_left (by omega) (by omega)
  have hdu : ∀ u, (modelFam K v m f T p₁ t₁ Mw hb).du u = (((T - 2) ^ f : ℕ) : ℝ) := by
    intro u
    show ((Fintype.card (Fin ((T - 2) ^ f)) : ℕ) : ℝ) = _
    rw [Fintype.card_fin]
  have hdM : ∀ u, (modelFam K v m f T p₁ t₁ Mw hb).dM u = (((T - 1) ^ f : ℕ) : ℝ) := by
    intro u
    show ((Fintype.card (Fin ((T - 2) ^ f) ⊕ Fin ((T - 1) ^ f - (T - 2) ^ f)) : ℕ) : ℝ) = _
    rw [hcard]
  have hapos : (0 : ℝ) < (((T - 2) ^ f : ℕ) : ℝ) := by exact_mod_cast ha
  have hltR : (((T - 2) ^ f : ℕ) : ℝ) < (((T - 1) ^ f : ℕ) : ℝ) := by exact_mod_cast hlt
  have hmemS : ∀ w : slopeLatticeData.FinPl K, w ∈ plOver K p₁ ∪ plOver K T ↔ prBelow w = p₁ ∨ prBelow w = T := by
    intro w
    rw [Finset.mem_union, mem_plOver hp, mem_plOver hTp]
  have hτR : ∀ w : slopeLatticeData.FinPl K, 0 ≤ (tau0 K p₁ t₁ w : ℝ) / ramE w := by
    intro w
    rw [twist_vector_div_ramification]
    split_ifs
    · positivity
    · exact le_rfl
  have hRd : 0 < ∑ w ∈ plOver K p₁ ∪ plOver K T, 2 * lE w *
      ((∑ _j : Fin m, ((tau0 K p₁ t₁ w : ℝ) / ramE w + 1 + 1 / 2 - 1 / 4)) - (tau0 K p₁ t₁ w : ℝ) / ramE w) := by
    have h1 : ∀ w : slopeLatticeData.FinPl K, 2 * lE w ≤ 2 * lE w *
        ((∑ _j : Fin m, ((tau0 K p₁ t₁ w : ℝ) / ramE w + 1 + 1 / 2 - 1 / 4)) - (tau0 K p₁ t₁ w : ℝ) / ramE w) := by
      intro w
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h3 := hτR w
      have h4 : (tau0 K p₁ t₁ w : ℝ) / ramE w + 1 + 1 / 2 - 1 / 4
          ≤ (m : ℝ) * ((tau0 K p₁ t₁ w : ℝ) / ramE w + 1 + 1 / 2 - 1 / 4) :=
        le_mul_of_one_le_left (by linarith) h2
      exact le_mul_of_one_le_right (mul_nonneg two_pos.le (lE_nonneg w)) (by linarith)
    have h5 : 2 * Real.log (p₁ : ℝ) ≤ ∑ w ∈ plOver K p₁ ∪ plOver K T, 2 * lE w := by
      rw [← sum_log_norm_over_prime (plOver K p₁ ∪ plOver K T) p₁ hp (fun w hw => (hmemS w).2 (Or.inl hw)), Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun w _ _ => mul_nonneg two_pos.le (lE_nonneg w))
    have h6 : 0 < Real.log (p₁ : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    have h7 := Finset.sum_le_sum (s := plOver K p₁ ∪ plOver K T) (fun w _ => h1 w)
    linarith
  refine ⟨modelFam K v m f T p₁ t₁ Mw hb, model_lat K v m f T p₁ t₁ Mw hb sg hT hsg hsg20 hMw,
    model_place K v m f T p₁ t₁ Mw hb bb hm hf hTp hp hne hT4 hsmall hTa, fun u => ⟨?_, ?_, rfl, le_max_right _ _, hRd⟩,
    ?_, ?_, ?_⟩
  · rw [hdu]; exact hapos
  · rw [hdu, hdM]; exact hltR
  · show 0 < 1 - ((Fintype.card (Fin ((T - 2) ^ f)) : ℕ) : ℝ)
      / ((Fintype.card (Fin ((T - 2) ^ f) ⊕ Fin ((T - 1) ^ f - (T - 2) ^ f)) : ℕ) : ℝ)
    rw [hcard, Fintype.card_fin, sub_pos, div_lt_one (lt_trans hapos hltR)]
    exact hltR
  · obtain ⟨w, hw⟩ := exists_place (K := K) hp
    exact ⟨w, (hmemS w).2 (Or.inl hw), hw⟩
  · have h1 : ∀ w : slopeLatticeData.FinPl K, prBelow w = p₁ → (tau0 K p₁ t₁ w : ℝ) / ramE w = (t₁ : ℝ) := by
      intro w hw
      rw [twist_vector_div_ramification, if_pos ((mem_plOver hp w).2 hw)]
    exact fun w _ hw => ⟨h1 w hw, fun _ => h1 w hw⟩
end Formalism.LFunctionChainParameters.LChain2
