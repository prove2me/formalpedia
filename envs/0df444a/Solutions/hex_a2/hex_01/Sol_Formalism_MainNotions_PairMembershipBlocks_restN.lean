-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.restN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T23:10:35.814544+00:00
-- url     : https://prove2.me/submissions/bdb9a7e2-807e-480a-8883-00edbd25af05

import Definitions.hex_55.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_LowestWeightNonposOffSet
import Definitions.hex_34.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_LevNMonomial
import Definitions.hex_48.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_MemSpanList
import Definitions.hex_95.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TypeBd
import Definitions.hex_36.hex_77.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_CompDEqHomComp
import Theorems.hex_dc.hex_a8.Thm_Formalism_MainNotions_PairMembershipBlocks_compD_eq_homComp
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_3d.hex_f7.Thm_Formalism_MainNotions_NormalSetCounting_NSet_le
import Theorems.hex_7d.hex_e6.Thm_Formalism_MainNotions_NormalSetCounting_NSet_lt
import Theorems.hex_8f.hex_64.Thm_Formalism_MainNotions_NormalSetCounting_jproj_ne
import Theorems.hex_f7.hex_3f.Thm_Formalism_MainNotions_NormalSetCounting_lam_prod_le
import Theorems.hex_0f.hex_f5.Thm_Formalism_MainNotions_NormalSetCounting_levN_zNo
import Theorems.hex_7d.hex_61.Thm_Formalism_MainNotions_NormalSetCounting_mem_NSet_fst
import Theorems.hex_30.hex_dc.Thm_Formalism_MainNotions_PairMembershipBlocks_typeBound_proved
import Theorems.hex_5d.hex_4c.Thm_Formalism_MainNotions_Proposition5Numerics_valComp
import Theorems.hex_f0.hex_b3.Thm_Formalism_MainNotions_TestSideWords_eeN_comm
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_TestSideWords_eeN_spec
import Theorems.hex_5c.hex_da.Thm_P2M_Formalism_MainNotions_NormalSetCounting_tl_surj__dd468f96bdba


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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.NormalSetCounting
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution (D : Formalism.BasicNotions.D7) : RestN := by
  intro p _ n' r K m _ _ _ O _ _ _ _ S hR hk Fr L₁ N₁ hV _ J _ Dt hT G hG dNo ka e he hne j u hu M
  obtain ⟨hJ, hnL, hsgn, -, -, -⟩ := hT
  have hY := levN_zNo p O hk Fr L₁ N₁ hV Dt.nL hJ hnL (fun i hi x hx hW => tl_surj' hV hJ hnL i hi x hx hW) G hG
  rw [hY] at hne
  have key : ∀ (u' : ℕ) (hu' : u' < Dt.nL j + r + 1) (Sz : Set ℤ),
      (∀ s, (⟨j, s⟩ : TL J Dt.nL r) ∈ NSet Dt.nL j u' ↔ posTL Fr (⟨j, s⟩ : TL J Dt.nL r) ∈ Sz) →
      lam1S LZ Sz (G (segZ j)) ≤ ((M : ℤ) : WithBot ℤ) → ka j u' 0 ≤ M := by
    intro u' hu' Sz hS hM
    have h1 := jproj_ne (normE p K Dt) (eeN D K Dt) (fun i => (eeN_spec D K Dt i).1) (fun i => (eeN_spec D K Dt i).2)
      (eeN_comm D K Dt S hR) (fun i => ka i.1 i.2.val) e he _ hne ⟨j, ⟨u', hu'⟩⟩
    have h2 := (typeBound_proved D (KK O) (TL J Dt.nL r) Dt.trueLet K (NSet Dt.nL j u') (eeN D K Dt ⟨j, ⟨u', hu'⟩⟩)
      (eeN_spec D K Dt ⟨j, ⟨u', hu'⟩⟩).1 (eeN_spec D K Dt ⟨j, ⟨u', hu'⟩⟩).2 _ _ h1).1 M
    apply h2
    rw [compD_eq_homComp]
    refine le_trans (valComp (KK O) (TL J Dt.nL r) K Dt.trueLet (NSet Dt.nL j u') _ dNo).2 ?_
    exact le_trans (lam_prod_le Dt hV hJ hnL hsgn G hG j _ Sz (fun t ht => mem_NSet_fst ht) hS) hM
  exact ⟨key u (by omega) _ fun s => NSet_lt hV hnL j u hu s, key (u + 1) (by omega) _ fun s => NSet_le hV hnL j u hu s⟩
end Formalism.MainNotions.PairMembershipBlocks
