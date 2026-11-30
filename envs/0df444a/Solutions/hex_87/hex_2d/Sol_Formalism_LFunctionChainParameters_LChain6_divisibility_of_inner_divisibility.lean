-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LChain6.divisibility_of_inner_divisibility
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T09:39:28.626578+00:00
-- url     : https://prove2.me/submissions/9b48e2ba-9fe0-4837-bfd6-4ac005a2b513

import Definitions.hex_8c.hex_f2.Def_Formalism_SizeWindowBrackets_SlopesFromSizeAndCount
import Definitions.hex_47.hex_6b.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ChainLatticeSizesModelEventually
import Definitions.hex_52.hex_df.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PrimeCongruenceConditions
import Definitions.hex_a1.hex_0a.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PBrDiv
import Definitions.hex_bd.hex_f8.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SecondPriceSumWeightsUncovered
import Definitions.hex_1a.hex_e7.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsOrthonormalFrameComplement
import Definitions.hex_e4.hex_62.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_DisplayedInequalitySharpHalf
import Definitions.hex_88.hex_f8.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PSmall
import Definitions.hex_8d.hex_76.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LocalizationStructureHolds
import Definitions.hex_a7.hex_5f.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_ZetaNegReal
import Definitions.hex_11.hex_58.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ChiEightNoRealZeroHypothesis
import Definitions.hex_4f.hex_33.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_AnalyticFirstToLatticeDiscriminant
import Theorems.hex_f7.hex_d0.Thm_Formalism_LFunctionChainParameters_LChain6_concl_transport
import Theorems.hex_bc.hex_a4.Thm_Formalism_LFunctionChainParameters_LChain6_second_conclusion_transport
import Theorems.hex_e9.hex_d2.Thm_Formalism_LFunctionChainParameters_LChain6_third_conclusion_transport
import Theorems.hex_11.hex_a9.Thm_Formalism_LFunctionChainParameters_LBrDiv_construct_divisibility_of_conclusion
import Theorems.hex_e4.hex_03.Thm_Formalism_LFunctionChainParameters_LBrDiv_construct_exponent_comparison
import Theorems.hex_3f.hex_f1.Thm_Formalism_LFunctionChainParameters_LBrDiv_construct_height_bound
import Theorems.hex_c5.hex_cb.Thm_Formalism_LFunctionChainParameters_LBrDiv_construct_height_comparison
import Theorems.hex_58.hex_d4.Thm_Formalism_LFunctionChainParameters_LBrDiv_divisibility_free_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField Matrix IsDedekindDomain
open Formalism.HN
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LChain6
open Formalism Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
  Formalism.LFunctionChainParameters.LChain2 Formalism.LFunctionChainParameters.LHost Formalism.LFunctionChainParameters.LBr2 Formalism.LFunctionChainParameters.LBrDiv Formalism.LFunctionChainParameters.SectionsFourToSixTransfer
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] {W : H → Type} [∀ u0, Fintype (W u0)] {m : ℕ}
namespace Formalism.LFunctionChainParameters.LChain6
theorem _root_.solution : DivOfDivIn (H := H) (W := W) (m := m) := by
  intro D ell G C N TT T2 a w Fm Rw logOm C0 g₁ g₂ hx hk hLa hlg hX' ⟨hR, hc1, hc2, hc3, hT, h2, h3, hF⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (divisibility_free_at _ _ _ _ _ _ C logOm).1
      (construct_divisibility_of_conclusion H W m G C D ell N TT T2 a w Fm logOm C0 (fun u0 => (Rw u0).D) (fun u0 => (Rw u0).XE)
        (fun u0 => (Rw u0).R) (fun u0 => (Rw u0).ψ) (fun u0 => (hR u0).1) (fun u0 => (hR u0).2.1) hX'
        (fun u0 => (hR u0).2.2.1) (fun u0 => (hR u0).2.2.2) hc1 hx hk hLa
        (fun u0 u => (concl_transport TT (topPhi H) (topEmb H) (aPhi a) (fun ρ => a ρ.2) (fun _ => rfl) _ _ _ _ _ _ _ _ _ _ _ _).1
          (hT u0 u)))
  · exact (construct_exponent_comparison H W m G C D ell N TT T2 a w Fm C0 ![g₁, g₂] hlg hc2 hx
      (fun u0 u => (second_conclusion_transport TT (topPhi H) (topEmb H) (aPhi a) (fun ρ => a ρ.2) (fun _ => rfl) _ _ _ _ _).1 (h2 u0 u))).2
  · exact construct_height_comparison H W m G C D ell N TT T2 a w Fm C0 hc3 hx hLa
      (fun u0 => (third_conclusion_transport TT (topPhi H) (topEmb H) (fun _ => aPhi a) (fun _ ρ => a ρ.2) (fun _ _ => rfl) _ _ _ _ _ _ _).1 (h3 u0))
  · exact construct_height_bound H W m G C D ell N TT T2 a w Fm (fun u0 => (Rw u0).D) (fun u0 => (Rw u0).XE)
        (fun u0 => (Rw u0).R) (fun u0 => (Rw u0).ψ) (fun u0 => (hR u0).1) (fun u0 => (hR u0).2.1) hX'
        (fun u0 => (hR u0).2.2.1) (fun u0 => (hR u0).2.2.2) hF
end Formalism.LFunctionChainParameters.LChain6
