-- Prove2me | solution 1 for DiscreteGroups.T1.G.uncutHalf_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:29:17.536328+00:00
-- url     : https://prove2.me/submissions/7ef3f45b-1344-4b3e-9a6c-e6204f4a2f56

import Definitions.hex_a8.hex_2b.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_UncutHalf
import Definitions.hex_1f.hex_ba.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_ExistsBumpOne
import Theorems.hex_17.hex_b7.Thm_DiscreteGroups_T1_G_aS_add
import Theorems.hex_eb.hex_38.Thm_DiscreteGroups_T1_G_exists_bump_one
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_70.hex_62.Thm_GlobalTheory_Mass_IsFinProj_continuous
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc PositivityTheory.Rg.BcB.E1
open scoped Classical
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace DiscreteGroups.T1.G
theorem _root_.solution (hA : AvgInt) (hK : KerEquiv) (hT : TwTrK) : UncutHalf := by
  intro E _ _ _ n hn D π hπ ι _ Φ₁ Φ₂ T₁ T₂ M k₁ k₂ a1 a2 hfin b1 b2 hv U Uπ Φ t c1 c2 hpi ht
  obtain ⟨hL, hG⟩ := hK E n hn D π hπ ι Φ₁ Φ₂ T₁ T₂ M k₁ k₂ a1 a2 hfin b1 b2 hv U Uπ Φ c1 c2 hpi
  obtain ⟨hint, htr⟩ := hT E n hn D π hπ ι Φ₁ Φ₂ T₁ T₂ M k₁ k₂ a1 a2 hfin b1 b2 hv U Uπ Φ t c1 c2 hpi ht
  refine ⟨hint, ?_⟩
  obtain ⟨w, wc, ws, w1⟩ := exists_bump_one
  have hc : Continuous (lInt0 D k₁ k₂ Uπ) := by
    unfold lInt0
    exact continuous_finset_sum _ fun i _ => ((hv.cont i).1).inner (Uπ.continuous.comp (hv.cont i).2)
  have e := (hA E n hn D _ hL hc hint w wc ws w1).2
  have hs : ∀ x, ∫ s : ℝ, lInt0 D k₁ k₂ Uπ (x * aS E n s) =
      (1 / 2 : ℂ) * ∫ s : ℝ, G2 D k₁ k₂ Uπ (x * aS E n s) x := by
    intro x
    have h1 : ∀ s, lInt0 D k₁ k₂ Uπ (x * aS E n s) = G2 D k₁ k₂ Uπ (x * aS E n (2 * s)) x := by
      intro s
      have h := hG (-s) (x * aS E n (2 * s)) x
      rw [mul_assoc, ← aS_add, neg_neg, show 2 * s + -s = s by ring] at h
      exact h
    simp_rw [h1]
    rw [Measure.integral_comp_mul_left (fun s => G2 D k₁ k₂ Uπ (x * aS E n s) x) 2,
      abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), Complex.real_smul]
    push_cast
    ring
  rw [e]
  simp_rw [hs]
  have h3 : ∀ x, w (ldet x) * ((1 / 2 : ℂ) * ∫ s : ℝ, G2 D k₁ k₂ Uπ (x * aS E n s) x) =
      (1 / 2 : ℂ) * (w (ldet x) * ∫ s : ℝ, G2 D k₁ k₂ Uπ (x * aS E n s) x) := fun x => by ring
  simp_rw [h3, integral_const_mul]
  rw [← htr w wc ws w1]
  ring
end DiscreteGroups.T1.G
