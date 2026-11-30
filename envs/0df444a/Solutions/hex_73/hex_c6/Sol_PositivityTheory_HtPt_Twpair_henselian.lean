-- Prove2me | solution 1 for PositivityTheory.HtPt.Twpair.henselian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:47:12.867907+00:00
-- url     : https://prove2.me/submissions/e872496d-b53d-4e5a-a15a-f03a190fdcf1

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsCharacters
import Definitions.hex_f2.hex_16.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpairAlg
import Theorems.hex_f0.hex_e3.Thm_PositivityTheory_HtPt_Twpair_mem_maximalIdeal_iff
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twpair
variable {C : Type} [Field C] {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C]
namespace PositivityTheory.HtPt.Twpair
theorem _root_.solution [IsAlgClosed C] [IsLocalRing O] (hv : v.Integers O) : HenselianLocalRing O where
  is_henselian f hf a₀ h₀ _ := by
    rw [mem_maximalIdeal_iff hv] at h₀
    have hm : (f.map (algebraMap O C)).Monic := hf.map _
    have e := (IsAlgClosed.splits (f.map (algebraMap O C))).eval_eq_prod_roots_of_monic hm (algebraMap O C a₀)
    rw [Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval] at e
    have : ∃ r ∈ (f.map (algebraMap O C)).roots, v (algebraMap O C a₀ - r) < 1 := by
      by_contra hne
      push Not at hne
      rw [e, map_multiset_prod] at h₀
      refine absurd h₀ (not_lt.2 (Multiset.one_le_prod_of_one_le fun x hx => ?_))
      simp only [Multiset.map_map, Multiset.mem_map] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      exact hne r hr
    obtain ⟨r, hr, hlt⟩ := this
    have hr1 : v r ≤ 1 := by
      have : r = algebraMap O C a₀ - (algebraMap O C a₀ - r) := by ring
      rw [this]
      exact v.map_sub_le (hv.map_le_one _) hlt.le
    obtain ⟨a, rfl⟩ := hv.exists_of_le_one hr1
    refine ⟨a, ?_, ?_⟩
    · have := (Polynomial.mem_roots hm.ne_zero).1 hr
      exact (Polynomial.isRoot_map_iff hv.hom_inj).1 this
    · rw [mem_maximalIdeal_iff hv, map_sub, Valuation.map_sub_swap]
      exact hlt
end PositivityTheory.HtPt.Twpair
