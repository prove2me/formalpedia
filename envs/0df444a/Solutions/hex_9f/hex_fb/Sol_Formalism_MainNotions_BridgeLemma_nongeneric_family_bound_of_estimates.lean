-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.nongeneric_family_bound_of_estimates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:03:11.058348+00:00
-- url     : https://prove2.me/submissions/7d23583b-7d40-47e6-9d16-9551ef30f23b

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c5.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ProductLValuesPolynomialBound
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Theorems.hex_2a.hex_21.Thm_Formalism_MainNotions_BridgeLemma_nongeneric_local_bound_of_estimates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (c : ℕ) (C₀ C : ℝ) (hC1 : (gainBoundConstant c C₀ : ℝ) ≤ C)
    (hC2 : (nongenericConstantNoGain c : ℝ) ≤ C)
    (h : ∀ x (i : Fm.Ix x), 4 * (Fm.D x i).R.rS + 7 ≤ (Fm.D x i).R.k → NGStepsAll (Fm.D x i).R.k (Fm.D x i).R.rS c C₀) :
    NonGenericAndKTwoTheorems.FamilyNonGenericLocalBound Fm C := fun x i hk => nongeneric_local_bound_of_estimates _ _ c C₀ C hC1 hC2 (h x i hk)
end Formalism.MainNotions.BridgeLemma
